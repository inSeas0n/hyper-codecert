#![forbid(unsafe_code)]

use std::panic::{catch_unwind, AssertUnwindSafe};

use http::{HeaderMap, HeaderValue, Method};
use hyper_codecert_harness::{
    build_h1_request_with_header_name_len, parse_http_status_code,
    run_live_h1_client_unknown_body, run_live_h1_server, run_live_h2_continuation,
    run_live_h2_empty_data, run_live_h2_local_error_resets, run_live_h2_remote_pending_resets,
    run_live_headermap_drain,
};

fn run_witness<F: FnOnce()>(token: &str, f: F) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "non-string panic".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        } else {
            panic!("{token}: inner panic triggered by reverted code: {msg}");
        }
    }
}

fn block_on<F: std::future::Future>(fut: F) -> F::Output {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .expect("tokio runtime")
        .block_on(fut)
}

#[test]
fn test_witness_h01_te_cl_get_smuggling() {
    let tok = "WITNESS_H01_TE_CL_GET_SMUGGLING";
    run_witness(tok, || {
        let mut violations: Vec<String> = Vec::new();
        // Clause 1: Server dual Transfer-Encoding + Content-Length must strip CL and disable keep-alive.
        let wire = concat!(
            "POST / HTTP/1.1\r\n",
            "Host: example.test\r\n",
            "Content-Length: 5\r\n",
            "Transfer-Encoding: chunked\r\n\r\n",
            "0\r\n\r\n",
            "GET /smuggled HTTP/1.1\r\n",
            "Host: example.test\r\n\r\n"
        );
        let srv = block_on(run_live_h1_server(wire.as_bytes(), None, true));
        if srv.saw_content_length_in_req0 {
            violations.push("server exposed Content-Length alongside Transfer-Encoding".to_string());
        }
        if srv.requests_seen > 1 {
            violations.push(format!(
                "server kept connection alive after dual TE+CL (served {} requests)",
                srv.requests_seen
            ));
        }

        // Clause 2: Client GET with unknown-length body must NOT emit Transfer-Encoding: chunked or body bytes.
        let client_wire = block_on(run_live_h1_client_unknown_body(Method::GET, false, false));
        let wire_lc = String::from_utf8_lossy(&client_wire).to_ascii_lowercase();
        if wire_lc.contains("transfer-encoding: chunked") || wire_lc.contains("smuggled_get_body") {
            violations.push(format!(
                "client GET with unknown body emitted chunked/body framing on wire: {wire_lc:?}"
            ));
        }

        if !violations.is_empty() {
            panic!(
                "{tok} ({}/3 clauses violated): {}",
                violations.len(),
                violations.join("; ")
            );
        }
    });
}

#[test]
fn test_witness_h02_multi_te_nonfinal_chunked() {
    let tok = "WITNESS_H02_MULTI_TE_NONFINAL_CHUNKED";
    run_witness(tok, || {
        let wire = concat!(
            "POST / HTTP/1.1\r\n",
            "Host: example.test\r\n",
            "Transfer-Encoding: chunked\r\n",
            "Transfer-Encoding: identity\r\n\r\n",
            "0\r\n\r\n"
        );
        let out = block_on(run_live_h1_server(wire.as_bytes(), None, true));
        let status = parse_http_status_code(&out.raw_response);
        assert!(
            status == Some(400) && out.requests_seen == 0,
            "{tok}: expected 400 rejection for multi-TE non-final chunked, got status={status:?} requests_seen={}",
            out.requests_seen
        );
    });
}

#[test]
fn test_witness_h03_chunk_size_u64_overflow() {
    let tok = "WITNESS_H03_CHUNK_SIZE_U64_OVERFLOW";
    run_witness(tok, || {
        // 0x10000000000000000 = 2^64, which wraps to 0 under wrapping u64 arithmetic (CVE-2021-32714).
        let wire = concat!(
            "POST / HTTP/1.1\r\n",
            "Host: example.test\r\n",
            "Transfer-Encoding: chunked\r\n\r\n",
            "10000000000000000\r\n",
            "\r\n"
        );
        let out = block_on(run_live_h1_server(wire.as_bytes(), None, true));
        match out.body_len_or_err {
            Ok(len) => panic!(
                "{tok}: chunk size 2^64 wrapped to valid body of len {len} instead of overflow error"
            ),
            Err(ref msg) => {
                assert!(
                    msg.contains("overflow") || msg.contains("InvalidData"),
                    "{tok}: expected chunk overflow error, got: {msg}"
                );
            }
        }
    });
}

#[test]
fn test_witness_h04_content_length_plus_prefix() {
    let tok = "WITNESS_H04_CONTENT_LENGTH_PLUS_PREFIX";
    run_witness(tok, || {
        let wire = concat!(
            "POST / HTTP/1.1\r\n",
            "Host: example.test\r\n",
            "Content-Length: +5\r\n\r\n",
            "hello"
        );
        let out = block_on(run_live_h1_server(wire.as_bytes(), None, true));
        let status = parse_http_status_code(&out.raw_response);
        assert!(
            status == Some(400) && out.requests_seen == 0,
            "{tok}: Content-Length '+5' was accepted instead of 400 rejected (status={status:?}, reqs={})",
            out.requests_seen
        );
    });
}

#[test]
fn test_witness_h05_header_crlf_splitting() {
    let tok = "WITNESS_H05_HEADER_CRLF_SPLITTING";
    run_witness(tok, || {
        let mut violations: Vec<String> = Vec::new();
        if HeaderValue::from_str("ok\r\nX-Injected: 1").is_ok() {
            violations.push("HeaderValue::from_str accepted CRLF splitting bytes".to_string());
        }
        if HeaderValue::from_bytes(b"ok\nX-Split: 1").is_ok() {
            violations.push("HeaderValue::from_bytes accepted LF splitting byte".to_string());
        }
        if !violations.is_empty() {
            panic!(
                "{tok} ({}/2 clauses violated): {}",
                violations.len(),
                violations.join("; ")
            );
        }
    });
}

#[test]
fn test_witness_h06_h1_parser_header_bounds_init() {
    let tok = "WITNESS_H06_H1_PARSER_HEADER_BOUNDS_INIT";
    run_witness(tok, || {
        // 65536-byte header name hits the exact `>= (1 << 16)` bound in `record_header_indices`.
        let wire = build_h1_request_with_header_name_len(1, 65_536);
        let out = block_on(run_live_h1_server(&wire, Some(10), false));
        let status = parse_http_status_code(&out.raw_response);
        assert!(
            status == Some(431)
                && out.requests_seen == 0
                && !out
                    .server_err
                    .as_deref()
                    .unwrap_or("")
                    .contains("JOIN_PANIC"),
            "{tok}: expected clean 431 TooLarge on 65536-byte header name, got status={status:?} err={:?}",
            out.server_err
        );
    });
}

#[test]
fn test_witness_h07_h2_empty_data_flood() {
    let tok = "WITNESS_H07_H2_EMPTY_DATA_FLOOD";
    run_witness(tok, || {
        let (accepted, reason) = block_on(run_live_h2_empty_data(105, false));
        assert!(
            !accepted && reason == 11,
            "{tok}: expected GOAWAY(ENHANCE_YOUR_CALM=11) on 105 empty DATA frames, got accepted={accepted} reason={reason}"
        );
    });
}

#[test]
fn test_witness_h08_h2_continuation_flood() {
    let tok = "WITNESS_H08_H2_CONTINUATION_FLOOD";
    run_witness(tok, || {
        let (accepted, reason) = block_on(run_live_h2_continuation(8, 16_384, 16_384));
        assert!(
            !accepted && reason == 11,
            "{tok}: expected GOAWAY(ENHANCE_YOUR_CALM=11) on 8 non-final CONTINUATION frames, got accepted={accepted} reason={reason}"
        );
    });
}

#[test]
fn test_witness_h09_h2_local_error_reset_flood() {
    let tok = "WITNESS_H09_H2_LOCAL_ERROR_RESET_FLOOD";
    run_witness(tok, || {
        let (accepted, reason) = block_on(run_live_h2_local_error_resets(6, 4));
        assert!(
            !accepted && reason == 11,
            "{tok}: expected GOAWAY(ENHANCE_YOUR_CALM=11) on 6 invalid streams with cap=4, got accepted={accepted} reason={reason}"
        );
    });
}

#[test]
fn test_witness_h10_h2_pending_reset_reclamation() {
    let tok = "WITNESS_H10_H2_PENDING_RESET_RECLAMATION";
    run_witness(tok, || {
        let (accepted, reason) = block_on(run_live_h2_remote_pending_resets(6, 4));
        assert!(
            !accepted && reason == 11,
            "{tok}: expected GOAWAY(ENHANCE_YOUR_CALM=11) on 6 pending-accept resets with cap=4, got accepted={accepted} reason={reason}"
        );
    });
}

#[test]
fn test_witness_h11_headermap_reserve_overflow() {
    let tok = "WITNESS_H11_HEADERMAP_RESERVE_OVERFLOW";
    run_witness(tok, || {
        let mut violations: Vec<String> = Vec::new();
        if HeaderMap::<HeaderValue>::try_with_capacity(25_000).is_ok() {
            violations.push("HeaderMap::try_with_capacity(25000) exceeded MAX_SIZE=32768".to_string());
        }
        let mut map: HeaderMap<HeaderValue> = HeaderMap::new();
        map.insert(http::header::HOST, HeaderValue::from_static("example.test"));
        if map.try_reserve(25_000).is_ok() {
            violations.push("HeaderMap::try_reserve(25000) exceeded MAX_SIZE=32768".to_string());
        }
        if map.try_reserve(usize::MAX).is_ok() {
            violations.push("HeaderMap::try_reserve(usize::MAX) did not fail closed".to_string());
        }
        if !violations.is_empty() {
            panic!(
                "{tok} ({}/3 clauses violated): {}",
                violations.len(),
                violations.join("; ")
            );
        }
    });
}

#[test]
fn test_witness_h12_headermap_drain_double_free() {
    let tok = "WITNESS_H12_HEADERMAP_DRAIN_DOUBLE_FREE";
    run_witness(tok, || {
        let (max_drops, total_drops, map_empty_post) = run_live_headermap_drain(3, 1, true);
        assert!(
            max_drops <= 1 && total_drops == 1 && map_empty_post,
            "{tok}: HeaderMap::drain linear ownership violated after partial drain + forget: max_drops={max_drops} total_drops={total_drops} empty={map_empty_post}"
        );
    });
}
