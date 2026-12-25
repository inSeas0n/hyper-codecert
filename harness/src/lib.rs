#![forbid(unsafe_code)]

use std::io;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};

use bytes::Bytes;
use http::{HeaderMap, HeaderValue, Method, Request, Response, StatusCode};
use http_body_util::{BodyExt, Full};
use hyper::body::{Body, Frame, Incoming, SizeHint};
use hyper::rt::{Read, ReadBufCursor, Write};
use hyper::service::service_fn;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt, ReadBuf};

/// Zero-unsafe adapter bridging `tokio::io::{AsyncRead, AsyncWrite}` to `hyper::rt::{Read, Write}`.
pub struct TokioIo<T> {
    inner: T,
}

impl<T> TokioIo<T> {
    pub fn new(inner: T) -> Self {
        Self { inner }
    }
}

impl<T: AsyncRead + Unpin> Read for TokioIo<T> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        mut buf: ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        let cap = buf.remaining().min(16_384);
        let mut tmp = vec![0u8; cap];
        let mut tbuf = ReadBuf::new(&mut tmp);
        match Pin::new(&mut self.inner).poll_read(cx, &mut tbuf) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(Err(e)) => Poll::Ready(Err(e)),
            Poll::Ready(Ok(())) => {
                let filled = tbuf.filled();
                if !filled.is_empty() {
                    buf.put_slice(filled);
                }
                Poll::Ready(Ok(()))
            }
        }
    }
}

impl<T: AsyncWrite + Unpin> Write for TokioIo<T> {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.inner).poll_write(cx, buf)
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.inner).poll_flush(cx)
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.inner).poll_shutdown(cx)
    }
}

/// A `hyper::body::Body` with `SizeHint::new()` (`BodyLength::Unknown`) yielding a single chunk,
/// used to exercise live `hyper::client::conn::http1` `Client::set_length` (`H01` / `CVE-2020-35863`).
pub struct UnknownLenBody {
    payload: Option<Bytes>,
}

impl UnknownLenBody {
    pub fn new(payload: &'static [u8]) -> Self {
        Self {
            payload: Some(Bytes::from_static(payload)),
        }
    }
}

impl Body for UnknownLenBody {
    type Data = Bytes;
    type Error = io::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Self::Data>, Self::Error>>> {
        match self.payload.take() {
            Some(b) => Poll::Ready(Some(Ok(Frame::data(b)))),
            None => Poll::Ready(None),
        }
    }

    fn size_hint(&self) -> SizeHint {
        SizeHint::new()
    }
}

/// Observed outcome of driving live `hyper::server::conn::http1` with raw HTTP/1.1 bytes.
#[derive(Debug, Clone)]
pub struct H1ServerOutcome {
    pub requests_seen: usize,
    pub saw_content_length_in_req0: bool,
    pub req0_body_exact_len: Option<u64>,
    pub body_len_or_err: Result<usize, String>,
    pub raw_response: Vec<u8>,
    pub server_err: Option<String>,
}

/// Drive live `hyper::server::conn::http1::Builder` over `tokio::io::duplex` with raw wire bytes.
pub async fn run_live_h1_server(
    raw_wire: &[u8],
    max_headers: Option<usize>,
    read_body: bool,
) -> H1ServerOutcome {
    let (mut client_io, server_io) = tokio::io::duplex(262_144);
    let requests_seen = Arc::new(AtomicUsize::new(0));
    let saw_cl_req0 = Arc::new(Mutex::new(false));
    let req0_exact_len: Arc<Mutex<Option<u64>>> = Arc::new(Mutex::new(None));
    let body_result: Arc<Mutex<Option<Result<usize, String>>>> = Arc::new(Mutex::new(None));

    let req_cnt = Arc::clone(&requests_seen);
    let saw_cl_c = Arc::clone(&saw_cl_req0);
    let exact_len_c = Arc::clone(&req0_exact_len);
    let body_res_c = Arc::clone(&body_result);

    let mut builder = hyper::server::conn::http1::Builder::new();
    builder.keep_alive(true);
    builder.half_close(true);
    if let Some(mh) = max_headers {
        builder.max_headers(mh);
    }

    let server_task = tokio::spawn(async move {
        let svc = service_fn(move |req: Request<Incoming>| {
            let req_cnt = Arc::clone(&req_cnt);
            let saw_cl_c = Arc::clone(&saw_cl_c);
            let exact_len_c = Arc::clone(&exact_len_c);
            let body_res_c = Arc::clone(&body_res_c);
            async move {
                let idx = req_cnt.fetch_add(1, Ordering::SeqCst);
                if idx == 0 {
                    let has_cl = req.headers().contains_key(http::header::CONTENT_LENGTH);
                    *saw_cl_c.lock().unwrap() = has_cl;
                    *exact_len_c.lock().unwrap() = req.body().size_hint().exact();
                }
                if read_body {
                    let res = match req.into_body().collect().await {
                        Ok(collected) => Ok(collected.to_bytes().len()),
                        Err(e) => Err(format!("{e:?}")),
                    };
                    if idx == 0 {
                        *body_res_c.lock().unwrap() = Some(res);
                    }
                } else if idx == 0 {
                    *body_res_c.lock().unwrap() = Some(Ok(0));
                }
                Ok::<_, hyper::Error>(Response::new(Full::new(Bytes::from_static(b"ok"))))
            }
        });
        builder.serve_connection(TokioIo::new(server_io), svc).await
    });

    let _ = client_io.write_all(raw_wire).await;
    let _ = client_io.shutdown().await;

    let mut raw_response = Vec::new();
    let _ = client_io.read_to_end(&mut raw_response).await;
    let server_err = match server_task.await {
        Ok(Ok(())) => None,
        Ok(Err(e)) => Some(format!("{e:?}")),
        Err(join_err) => Some(format!("JOIN_PANIC: {join_err}")),
    };

    let body_len_or_err = body_result
        .lock()
        .unwrap()
        .clone()
        .unwrap_or_else(|| Err("no_request_reached_service".to_string()));

    let saw_cl = *saw_cl_req0.lock().unwrap();
    let exact_len = *req0_exact_len.lock().unwrap();
    H1ServerOutcome {
        requests_seen: requests_seen.load(Ordering::SeqCst),
        saw_content_length_in_req0: saw_cl,
        req0_body_exact_len: exact_len,
        body_len_or_err,
        raw_response,
        server_err,
    }
}

/// Drive live `hyper::client::conn::http1` sending an `UnknownLenBody` request and return raw wire bytes.
pub async fn run_live_h1_client_unknown_body(
    method: Method,
    explicit_te: bool,
    explicit_cl: bool,
) -> Vec<u8> {
    let (client_io, mut server_io) = tokio::io::duplex(65_536);

    let capture_task = tokio::spawn(async move {
        let mut wire = Vec::new();
        let mut chunk = [0u8; 4096];
        loop {
            match tokio::time::timeout(
                std::time::Duration::from_millis(120),
                server_io.read(&mut chunk),
            )
            .await
            {
                Ok(Ok(0)) | Err(_) => break,
                Ok(Ok(n)) => {
                    wire.extend_from_slice(&chunk[..n]);
                    if wire.windows(4).any(|w| w == b"\r\n\r\n") {
                        // Give client a tiny window to flush any body bytes if it emits them.
                        let _ = tokio::time::timeout(
                            std::time::Duration::from_millis(25),
                            server_io.read(&mut chunk),
                        )
                        .await
                        .map(|r| {
                            if let Ok(m) = r {
                                if m > 0 {
                                    wire.extend_from_slice(&chunk[..m]);
                                }
                            }
                        });
                        break;
                    }
                }
                Ok(Err(_)) => break,
            }
        }
        let _ = server_io
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
            .await;
        let _ = server_io.shutdown().await;
        wire
    });

    let (mut sender, conn) = hyper::client::conn::http1::handshake(TokioIo::new(client_io))
        .await
        .expect("hyper client handshake");
    let conn_task = tokio::spawn(async move {
        let _ = conn.await;
    });

    let mut req_builder = Request::builder().method(method).uri("http://example.test/");
    if explicit_te {
        req_builder = req_builder.header(http::header::TRANSFER_ENCODING, "chunked");
    }
    if explicit_cl {
        req_builder = req_builder.header(http::header::CONTENT_LENGTH, "17");
    }
    let req = req_builder
        .body(UnknownLenBody::new(b"SMUGGLED_GET_BODY"))
        .expect("build request");
    let _ = sender.send_request(req).await;
    drop(sender);
    let _ = conn_task.await;
    capture_task.await.expect("capture wire bytes")
}

/// Encode an HTTP/2 9-byte frame header matching Lean `SlotBH2FrameFloodReclaim.encodeH2FrameHeader`.
pub fn encode_h2_frame_header(payload_len: u32, frame_type: u8, flags: u8, stream_id: u32) -> [u8; 9] {
    let sid = stream_id & 0x7fff_ffff;
    [
        ((payload_len >> 16) & 0xff) as u8,
        ((payload_len >> 8) & 0xff) as u8,
        (payload_len & 0xff) as u8,
        frame_type,
        flags,
        ((sid >> 24) & 0xff) as u8,
        ((sid >> 16) & 0xff) as u8,
        ((sid >> 8) & 0xff) as u8,
        (sid & 0xff) as u8,
    ]
}

pub const H2_CLIENT_PREFACE: &[u8] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";

/// Minimal HPACK-encoded request block: `:method GET` (`0x82`), `:scheme http` (`0x86`), `:path /` (`0x84`).
pub const H2_MINIMAL_GET_HPACK: &[u8] = &[0x82, 0x86, 0x84];

/// Minimal HPACK-encoded POST request block with `content-length: 5` (for H09 END_STREAM protocol error).
pub fn h2_invalid_eos_cl5_hpack() -> Vec<u8> {
    let mut b = vec![0x83, 0x86, 0x84]; // :method POST, :scheme http, :path /
    // Literal without indexing, indexed name 28 (`content-length`), value "5"
    b.push(0x0f);
    b.push(0x0d); // 15 + 13 = 28
    b.push(0x01); // len = 1
    b.push(b'5');
    b
}

/// Scan raw server-to-client HTTP/2 frames for a `GOAWAY` frame (type `0x07`) and return its 32-bit error code.
pub fn find_h2_goaway_reason(wire: &[u8]) -> Option<u32> {
    let mut pos = 0usize;
    while pos + 9 <= wire.len() {
        let len = ((wire[pos] as usize) << 16)
            | ((wire[pos + 1] as usize) << 8)
            | (wire[pos + 2] as usize);
        let ftype = wire[pos + 3];
        let payload_start = pos + 9;
        let payload_end = payload_start.saturating_add(len);
        if payload_end > wire.len() {
            break;
        }
        if ftype == 0x07 && len >= 8 {
            let err_code = u32::from_be_bytes([
                wire[payload_start + 4],
                wire[payload_start + 5],
                wire[payload_start + 6],
                wire[payload_start + 7],
            ]);
            return Some(err_code);
        }
        pos = payload_end;
    }
    None
}

/// Wait briefly for the server's initial SETTINGS frame, then send SETTINGS ACK so server-side
/// settings (`max_header_list_size`, `max_frame_size`, etc.) are active before frames arrive.
async fn h2_handshake_raw_client(client_io: &mut tokio::io::DuplexStream) {
    client_io
        .write_all(H2_CLIENT_PREFACE)
        .await
        .expect("write h2 preface");
    // Client empty SETTINGS frame
    client_io
        .write_all(&encode_h2_frame_header(0, 0x04, 0x00, 0))
        .await
        .expect("write client settings");
    // Read at least the server's initial SETTINGS frame header
    let mut tmp = [0u8; 256];
    let _ = tokio::time::timeout(std::time::Duration::from_millis(80), client_io.read(&mut tmp)).await;
    // Acknowledge server SETTINGS so FramedRead applies configured max_header_list_size/max_frame_size
    client_io
        .write_all(&encode_h2_frame_header(0, 0x04, 0x01, 0))
        .await
        .expect("write settings ack");
    let _ = client_io.flush().await;
}

/// Drive live `h2::server` for H07 (empty non-EOS DATA frame flood).
/// Returns `(accepted_without_goaway, goaway_reason_code)`.
pub async fn run_live_h2_empty_data(num_empty: usize, send_non_empty_between: bool) -> (bool, u32) {
    let (mut client_io, server_io) = tokio::io::duplex(262_144);

    let server_task = tokio::spawn(async move {
        let mut conn = match h2::server::handshake(server_io).await {
            Ok(c) => c,
            Err(_) => return Some(11u32),
        };
        let mut goaway_code: Option<u32> = None;
        while let Some(res) = conn.accept().await {
            match res {
                Ok((req, _send_resp)) => {
                    let mut body = req.into_body();
                    tokio::spawn(async move {
                        while let Some(chunk) = body.data().await {
                            if chunk.is_err() {
                                break;
                            }
                        }
                    });
                }
                Err(e) => {
                    goaway_code = e.reason().map(u32::from).or(Some(11));
                    break;
                }
            }
        }
        goaway_code
    });

    h2_handshake_raw_client(&mut client_io).await;

    // Open stream 1 with HEADERS (END_HEADERS = 0x04, NOT END_STREAM)
    let hdr_head = encode_h2_frame_header(H2_MINIMAL_GET_HPACK.len() as u32, 0x01, 0x04, 1);
    let _ = client_io.write_all(&hdr_head).await;
    let _ = client_io.write_all(H2_MINIMAL_GET_HPACK).await;

    let empty_data = encode_h2_frame_header(0, 0x00, 0x00, 1);
    let one_byte_data = encode_h2_frame_header(1, 0x00, 0x00, 1);
    for _ in 0..num_empty {
        if client_io.write_all(&empty_data).await.is_err() {
            break;
        }
        if send_non_empty_between {
            if client_io.write_all(&one_byte_data).await.is_err() {
                break;
            }
            if client_io.write_all(b"x").await.is_err() {
                break;
            }
        }
    }
    // End stream cleanly with empty EOS DATA
    let _ = client_io.write_all(&encode_h2_frame_header(0, 0x00, 0x01, 1)).await;
    let _ = client_io.flush().await;
    tokio::time::sleep(std::time::Duration::from_millis(25)).await;
    let _ = client_io.shutdown().await;

    let mut srv_wire = Vec::new();
    let _ = tokio::time::timeout(
        std::time::Duration::from_millis(150),
        client_io.read_to_end(&mut srv_wire),
    )
    .await;

    let srv_goaway = tokio::time::timeout(std::time::Duration::from_millis(300), server_task)
        .await
        .ok()
        .and_then(|r| r.ok())
        .flatten();
    let wire_goaway = find_h2_goaway_reason(&srv_wire);
    let reason = wire_goaway.or(srv_goaway).unwrap_or(0);
    (reason == 0, reason)
}

/// Drive live `h2::server` for H08 (`CONTINUATION` header-block flood ceiling).
/// Returns `(accepted_without_goaway, goaway_reason_code)`.
pub async fn run_live_h2_continuation(
    num_non_final_cont: usize,
    max_header_list_size: u32,
    max_frame_size: u32,
) -> (bool, u32) {
    let (mut client_io, server_io) = tokio::io::duplex(262_144);

    let server_task = tokio::spawn(async move {
        let mut builder = h2::server::Builder::new();
        builder.max_header_list_size(max_header_list_size);
        builder.max_frame_size(max_frame_size);
        let mut conn = match builder.handshake::<_, Bytes>(server_io).await {
            Ok(c) => c,
            Err(_) => return Some(11u32),
        };
        while let Some(res) = conn.accept().await {
            if let Err(e) = res {
                return e.reason().map(u32::from).or(Some(11));
            }
        }
        None
    });

    h2_handshake_raw_client(&mut client_io).await;

    // Give server a moment to apply our SETTINGS ACK before sending HEADERS + CONTINUATIONs
    tokio::time::sleep(std::time::Duration::from_millis(15)).await;

    // Initial HEADERS without END_HEADERS (flags = 0x01 END_STREAM only)
    let hdr_head = encode_h2_frame_header(H2_MINIMAL_GET_HPACK.len() as u32, 0x01, 0x01, 1);
    let _ = client_io.write_all(&hdr_head).await;
    let _ = client_io.write_all(H2_MINIMAL_GET_HPACK).await;

    // Send `num_non_final_cont` empty CONTINUATION frames WITHOUT END_HEADERS (flags = 0x00)
    let cont_non_final = encode_h2_frame_header(0, 0x09, 0x00, 1);
    for _ in 0..num_non_final_cont {
        if client_io.write_all(&cont_non_final).await.is_err() {
            break;
        }
    }
    // Finish with final CONTINUATION (END_HEADERS = 0x04)
    let _ = client_io
        .write_all(&encode_h2_frame_header(0, 0x09, 0x04, 1))
        .await;
    let _ = client_io.flush().await;
    tokio::time::sleep(std::time::Duration::from_millis(25)).await;
    let _ = client_io.shutdown().await;

    let mut srv_wire = Vec::new();
    let _ = tokio::time::timeout(
        std::time::Duration::from_millis(150),
        client_io.read_to_end(&mut srv_wire),
    )
    .await;

    let srv_goaway = tokio::time::timeout(std::time::Duration::from_millis(300), server_task)
        .await
        .ok()
        .and_then(|r| r.ok())
        .flatten();
    let wire_goaway = find_h2_goaway_reason(&srv_wire);
    let reason = wire_goaway.or(srv_goaway).unwrap_or(0);
    (reason == 0, reason)
}

/// Drive live `h2::server` for H09 (`max_local_error_reset_streams` budget).
/// Sends `num_invalid_streams` streams with `END_STREAM` + `content-length: 5`, triggering
/// library-generated `RST_STREAM(PROTOCOL_ERROR)` on every stream until GOAWAY.
pub async fn run_live_h2_local_error_resets(
    num_invalid_streams: usize,
    max_local_resets: usize,
) -> (bool, u32) {
    let (mut client_io, server_io) = tokio::io::duplex(262_144);

    let server_task = tokio::spawn(async move {
        let mut builder = h2::server::Builder::new();
        builder.max_local_error_reset_streams(Some(max_local_resets));
        let mut conn = match builder.handshake::<_, Bytes>(server_io).await {
            Ok(c) => c,
            Err(_) => return Some(11u32),
        };
        while let Some(res) = conn.accept().await {
            if let Err(e) = res {
                return e.reason().map(u32::from).or(Some(11));
            }
        }
        None
    });

    h2_handshake_raw_client(&mut client_io).await;

    let bad_hpack = h2_invalid_eos_cl5_hpack();
    for i in 0..num_invalid_streams {
        let sid = (2 * i + 1) as u32;
        // HEADERS with END_STREAM (0x01) | END_HEADERS (0x04) = 0x05 + content-length: 5
        let head = encode_h2_frame_header(bad_hpack.len() as u32, 0x01, 0x05, sid);
        if client_io.write_all(&head).await.is_err() {
            break;
        }
        if client_io.write_all(&bad_hpack).await.is_err() {
            break;
        }
    }
    let _ = client_io.flush().await;
    tokio::time::sleep(std::time::Duration::from_millis(25)).await;
    let _ = client_io.shutdown().await;

    let mut srv_wire = Vec::new();
    let _ = tokio::time::timeout(
        std::time::Duration::from_millis(150),
        client_io.read_to_end(&mut srv_wire),
    )
    .await;

    let srv_goaway = tokio::time::timeout(std::time::Duration::from_millis(300), server_task)
        .await
        .ok()
        .and_then(|r| r.ok())
        .flatten();
    let wire_goaway = find_h2_goaway_reason(&srv_wire);
    let reason = wire_goaway.or(srv_goaway).unwrap_or(0);
    (reason == 0, reason)
}

/// Drive live `h2::server` for H10 (`max_pending_accept_reset_streams` / `CVE-2023-26964`).
/// Opens streams with `HEADERS` and immediately sends `RST_STREAM` before the server calls `accept()`.
pub async fn run_live_h2_remote_pending_resets(
    num_rapid_resets: usize,
    max_pending_resets: usize,
) -> (bool, u32) {
    let (mut client_io, server_io) = tokio::io::duplex(262_144);
    let (tx_ready, rx_ready) = tokio::sync::oneshot::channel::<()>();

    let server_task = tokio::spawn(async move {
        let mut builder = h2::server::Builder::new();
        builder.max_pending_accept_reset_streams(max_pending_resets);
        let mut conn = match builder.handshake::<_, Bytes>(server_io).await {
            Ok(c) => c,
            Err(_) => return Some(11u32),
        };
        // Wait until client has written all rapid-reset pairs into the pipe, then poll connection
        // using `poll_closed`? No: calling `accept()` once processes queued frames in the buffer
        // in one codec pass before returning the first pending stream (or immediate GOAWAY error!).
        let _ = rx_ready.await;
        while let Some(res) = conn.accept().await {
            if let Err(e) = res {
                return e.reason().map(u32::from).or(Some(11));
            }
        }
        None
    });

    h2_handshake_raw_client(&mut client_io).await;

    for i in 0..num_rapid_resets {
        let sid = (2 * i + 1) as u32;
        let hdr = encode_h2_frame_header(H2_MINIMAL_GET_HPACK.len() as u32, 0x01, 0x04, sid);
        let _ = client_io.write_all(&hdr).await;
        let _ = client_io.write_all(H2_MINIMAL_GET_HPACK).await;
        // Immediate RST_STREAM (type 0x03, payload 4 bytes CANCEL = 0x08)
        let rst = encode_h2_frame_header(4, 0x03, 0x00, sid);
        let _ = client_io.write_all(&rst).await;
        let _ = client_io.write_all(&8u32.to_be_bytes()).await;
    }
    let _ = client_io.flush().await;
    let _ = tx_ready.send(());
    tokio::time::sleep(std::time::Duration::from_millis(30)).await;
    let _ = client_io.shutdown().await;

    let mut srv_wire = Vec::new();
    let _ = tokio::time::timeout(
        std::time::Duration::from_millis(150),
        client_io.read_to_end(&mut srv_wire),
    )
    .await;

    let srv_goaway = tokio::time::timeout(std::time::Duration::from_millis(300), server_task)
        .await
        .ok()
        .and_then(|r| r.ok())
        .flatten();
    let wire_goaway = find_h2_goaway_reason(&srv_wire);
    let reason = wire_goaway.or(srv_goaway).unwrap_or(0);
    (reason == 0, reason)
}

/// Zero-heap-allocation drop-counting probe for `H12` (`HeaderMap::drain` linear ownership).
/// Uses a static `[AtomicUsize; 16]` table + static `StandardHeader` keys so even a reverted
/// `HeaderMap::drain` double-drop is observed deterministically without heap corruption.
pub static DRAIN_DROP_COUNTERS: [AtomicUsize; 16] = [
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
    AtomicUsize::new(0),
];

pub static DRAIN_TEST_MUTEX: Mutex<()> = Mutex::new(());

#[derive(Debug)]
pub struct DropProbe {
    pub slot: usize,
}

impl Drop for DropProbe {
    fn drop(&mut self) {
        if self.slot < DRAIN_DROP_COUNTERS.len() {
            DRAIN_DROP_COUNTERS[self.slot].fetch_add(1, Ordering::SeqCst);
        }
    }
}

/// Standard (zero-heap-allocation) header names for deterministic `HeaderMap<DropProbe>` testing.
pub fn standard_header_key(idx: usize) -> http::header::HeaderName {
    match idx % 8 {
        0 => http::header::HOST,
        1 => http::header::ACCEPT,
        2 => http::header::USER_AGENT,
        3 => http::header::CONTENT_TYPE,
        4 => http::header::CACHE_CONTROL,
        5 => http::header::CONNECTION,
        6 => http::header::AUTHORIZATION,
        _ => http::header::REFERER,
    }
}

/// Execute `HeaderMap<DropProbe>::drain()` and return `(max_drops_any_slot, total_drops, map_empty_post_drain)`.
pub fn run_live_headermap_drain(
    initial_len: usize,
    consumed: usize,
    forget_drain: bool,
) -> (usize, usize, bool) {
    let _guard = DRAIN_TEST_MUTEX.lock().unwrap();
    for c in &DRAIN_DROP_COUNTERS {
        c.store(0, Ordering::SeqCst);
    }
    let mut map: HeaderMap<DropProbe> = HeaderMap::default();
    for i in 0..initial_len {
        map.insert(standard_header_key(i), DropProbe { slot: i });
    }
    let mut drain = map.drain();
    let take_n = consumed.min(initial_len);
    for _ in 0..take_n {
        let item = drain.next();
        assert!(item.is_some());
        drop(item);
    }
    if forget_drain {
        std::mem::forget(drain);
    } else {
        drop(drain);
    }
    let map_empty_post_drain = map.is_empty();
    drop(map);

    let mut max_drops = 0usize;
    let mut total_drops = 0usize;
    for i in 0..initial_len {
        let d = DRAIN_DROP_COUNTERS[i].load(Ordering::SeqCst);
        if d > max_drops {
            max_drops = d;
        }
        total_drops += d;
    }
    (max_drops, total_drops, map_empty_post_drain)
}

/// Build an HTTP/1.1 raw request with `hdr_count` headers where header 0 has name length `name_len`.
pub fn build_h1_request_with_header_name_len(hdr_count: usize, name_len: usize) -> Vec<u8> {
    let mut req = Vec::with_capacity(name_len + hdr_count * 20 + 64);
    req.extend_from_slice(b"GET / HTTP/1.1\r\n");
    if hdr_count > 0 {
        let name: Vec<u8> = vec![b'a'; name_len.max(1)];
        req.extend_from_slice(&name);
        req.extend_from_slice(b": 1\r\n");
        for i in 1..hdr_count {
            req.extend_from_slice(format!("x-h-{i}: 1\r\n").as_bytes());
        }
    }
    req.extend_from_slice(b"\r\n");
    req
}

/// Construct a clean `HeaderValue` (helper for H05 response splitting check).
pub fn try_make_header_value(allow_opaque: bool, bytes: &[u8]) -> bool {
    if allow_opaque {
        HeaderValue::from_bytes(bytes).is_ok()
    } else {
        match std::str::from_utf8(bytes) {
            Ok(s) => HeaderValue::from_str(s).is_ok(),
            Err(_) => false,
        }
    }
}

/// Extract HTTP status code from raw HTTP/1.1 response bytes (e.g. `HTTP/1.1 200 OK\r\n` -> `Some(200)`).
pub fn parse_http_status_code(raw: &[u8]) -> Option<u16> {
    let line_end = raw.windows(2).position(|w| w == b"\r\n").unwrap_or(raw.len());
    let line = std::str::from_utf8(&raw[..line_end]).ok()?;
    let mut parts = line.split_whitespace();
    let _ver = parts.next()?;
    let code_str = parts.next()?;
    let code: u16 = code_str.parse().ok()?;
    StatusCode::from_u16(code).ok().map(|s| s.as_u16())
}
