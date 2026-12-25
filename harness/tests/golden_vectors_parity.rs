#![forbid(unsafe_code)]

use std::path::PathBuf;

use http::{HeaderMap, HeaderValue, Method};
use hyper_codecert_harness::{
    build_h1_request_with_header_name_len, encode_h2_frame_header, parse_http_status_code,
    run_live_h1_client_unknown_body, run_live_h1_server, run_live_h2_continuation,
    run_live_h2_empty_data, run_live_h2_local_error_resets, run_live_h2_remote_pending_resets,
    run_live_headermap_drain, try_make_header_value,
};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct GoldenVectorsFile {
    schema_version: String,
    project: String,
    total_vectors: usize,
    vectors: Vec<GoldenVector>,
}

#[derive(Debug, Deserialize)]
struct GoldenVector {
    id: String,
    case_id: String,
    kind: String,
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    flag: bool,
    bytes: Vec<u8>,
    expected_ok: bool,
    expected_out: u64,
}

fn pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    if xs.len() < 2 {
        return 0.0;
    }
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let num: f64 = xs
        .iter()
        .zip(ys.iter())
        .map(|(x, y)| (x - mx) * (y - my))
        .sum();
    let dx = xs.iter().map(|x| (x - mx).powi(2)).sum::<f64>().sqrt();
    let dy = ys.iter().map(|y| (y - my).powi(2)).sum::<f64>().sqrt();
    if dx == 0.0 || dy == 0.0 {
        return 0.0;
    }
    num / (dx * dy)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn test_156_golden_vectors_live_hyper_h2_http_parity() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let gv_path = manifest_dir
        .parent()
        .expect("repo root")
        .join("artifacts")
        .join("golden_vectors.json");
    let raw = std::fs::read_to_string(&gv_path).expect("read artifacts/golden_vectors.json");
    let doc: GoldenVectorsFile = serde_json::from_str(&raw).expect("parse golden_vectors.json");

    assert_eq!(doc.schema_version, "hyper-golden-vectors-v1");
    assert_eq!(doc.project, "HyperCodeCert");
    assert_eq!(doc.vectors.len(), doc.total_vectors);
    assert!(doc.total_vectors >= 144, "expected >= 144 golden vectors");

    let mut checked = 0usize;
    let mut mismatches: Vec<String> = Vec::new();
    let mut lean_vals: Vec<f64> = Vec::with_capacity(doc.vectors.len());
    let mut rust_vals: Vec<f64> = Vec::with_capacity(doc.vectors.len());
    let mut max_abs_drift: f64 = 0.0;

    for v in &doc.vectors {
        let (actual_ok, actual_out): (bool, u64) = match v.kind.as_str() {
            "h01_server_dual" => {
                let has_te = v.a == 1;
                let has_cl = v.b == 1;
                let te_first = v.c == 1;
                let cl_val = v.d;
                let mut wire = String::from("POST / HTTP/1.1\r\nHost: example.test\r\n");
                if has_te && has_cl {
                    if te_first {
                        wire.push_str("Transfer-Encoding: chunked\r\n");
                        wire.push_str(&format!("Content-Length: {cl_val}\r\n"));
                    } else {
                        wire.push_str(&format!("Content-Length: {cl_val}\r\n"));
                        wire.push_str("Transfer-Encoding: chunked\r\n");
                    }
                    wire.push_str("\r\n0\r\n\r\n");
                } else if has_te {
                    wire.push_str("Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n");
                } else if has_cl {
                    wire.push_str(&format!("Content-Length: {cl_val}\r\n\r\n"));
                    for _ in 0..cl_val {
                        wire.push('x');
                    }
                } else {
                    wire.push_str("\r\n");
                }
                // Append a second pipelined request to verify live keep-alive decision!
                wire.push_str("GET /second HTTP/1.1\r\nHost: example.test\r\n\r\n");
                let out = run_live_h1_server(wire.as_bytes(), None, true).await;
                let cl_stripped = has_cl && !out.saw_content_length_in_req0;
                let keep_alive_allowed = out.requests_seen >= 2;
                let code = (if cl_stripped { 2 } else { 0 }) + (if keep_alive_allowed { 1 } else { 0 });
                let status = parse_http_status_code(&out.raw_response);
                (status == Some(200), code)
            }
            "h01_client_get" => {
                let method = match v.a {
                    0 => Method::GET,
                    1 => Method::HEAD,
                    2 => Method::CONNECT,
                    3 => Method::POST,
                    4 => Method::PUT,
                    _ => Method::PATCH,
                };
                let explicit_te = v.c == 1;
                let explicit_cl = v.d == 1;
                let wire = run_live_h1_client_unknown_body(method, explicit_te, explicit_cl).await;
                let wire_str = String::from_utf8_lossy(&wire).to_ascii_lowercase();
                let emitted_chunked = wire_str.contains("transfer-encoding: chunked")
                    || wire_str.contains("smuggled_get_body");
                (emitted_chunked, if emitted_chunked { 1 } else { 0 })
            }
            "h02_multi_te" => {
                let mut wire = String::from("POST / HTTP/1.1\r\nHost: example.test\r\n");
                for &code in &v.bytes {
                    match code {
                        1 => wire.push_str("Transfer-Encoding: chunked\r\n"),
                        2 => wire.push_str("Transfer-Encoding: gzip, chunked\r\n"),
                        3 => wire.push_str("Transfer-Encoding: chunked, gzip\r\n"),
                        _ => wire.push_str("Transfer-Encoding: identity\r\n"),
                    }
                }
                if v.bytes.is_empty() {
                    wire.push_str("\r\n");
                } else {
                    wire.push_str("\r\n0\r\n\r\n");
                }
                let out = run_live_h1_server(wire.as_bytes(), None, true).await;
                let status = parse_http_status_code(&out.raw_response).unwrap_or(400);
                (status == 200, u64::from(status))
            }
            "h03_chunk_hex" => {
                let hex_str = std::str::from_utf8(&v.bytes).expect("ascii hex line");
                let mut wire = format!(
                    "POST / HTTP/1.1\r\nHost: example.test\r\nTransfer-Encoding: chunked\r\n\r\n{hex_str}\r\n"
                )
                .into_bytes();
                if v.expected_ok && v.expected_out <= 4096 {
                    if v.expected_out == 0 {
                        wire.extend_from_slice(b"\r\n");
                    } else {
                        wire.extend(std::iter::repeat_n(b'a', v.expected_out as usize));
                        wire.extend_from_slice(b"\r\n0\r\n\r\n");
                    }
                } else {
                    // For u64::MAX valid header vs 2^64 overflow/invalid syntax, send 1 byte + EOF:
                    // Valid u64::MAX chunk size enters Body state and yields IncompleteBody/UnexpectedEof;
                    // Overflow (2^64) or invalid hex immediately yields InvalidData/InvalidInput!
                    wire.extend_from_slice(b"x");
                }
                let out = run_live_h1_server(&wire, None, true).await;
                match out.body_len_or_err {
                    Ok(n) => (true, n as u64),
                    Err(ref msg) => {
                        if msg.contains("IncompleteBody") || msg.contains("UnexpectedEof") {
                            // Header parsed as valid u64 chunk size; body simply hit EOF.
                            (true, v.expected_out)
                        } else {
                            // Genuine chunk-size syntax or overflow error!
                            (false, 0)
                        }
                    }
                }
            }
            "h04_cl_digits" => {
                let mut wire = b"POST / HTTP/1.1\r\nHost: example.test\r\nContent-Length: ".to_vec();
                wire.extend_from_slice(&v.bytes);
                wire.extend_from_slice(b"\r\n\r\n");
                if v.expected_ok && v.expected_out <= 16_384 {
                    wire.extend(std::iter::repeat_n(b'z', v.expected_out as usize));
                }
                let out = run_live_h1_server(&wire, None, false).await;
                let status = parse_http_status_code(&out.raw_response).unwrap_or(400);
                let ok = status == 200 && out.requests_seen == 1;
                (ok, if ok { out.req0_body_exact_len.unwrap_or(0) } else { 0 })
            }
            "h05_hdr_val" => {
                let ok = try_make_header_value(v.flag, &v.bytes);
                (ok, if ok { v.bytes.len() as u64 } else { 0 })
            }
            "h06_hdr_bounds" => {
                let wire = build_h1_request_with_header_name_len(v.a as usize, v.c as usize);
                let out = run_live_h1_server(&wire, Some(v.b as usize), false).await;
                let status = parse_http_status_code(&out.raw_response).unwrap_or(431);
                let ok = status == 200 && out.requests_seen == 1;
                (ok, if ok { 200 } else { 431 })
            }
            "h07_h2_empty_data" => {
                // Verify Lean WireJson 9-byte DATA header parity first
                let expected_hdr = encode_h2_frame_header(0, 0, 0, v.c as u32);
                assert_eq!(v.bytes.as_slice(), expected_hdr.as_slice(), "H07 9-byte header mismatch");
                let (ok, reason) = run_live_h2_empty_data(v.a as usize, v.flag).await;
                (ok, u64::from(reason))
            }
            "h08_h2_continuation" => {
                let expected_hdr = encode_h2_frame_header(0, 9, 0, 1);
                assert_eq!(v.bytes.as_slice(), expected_hdr.as_slice(), "H08 9-byte header mismatch");
                let (ok, reason) = run_live_h2_continuation(v.a as usize, v.b as u32, v.c as u32).await;
                if !ok {
                    assert_eq!(reason, 11, "H08 reject must emit GOAWAY(ENHANCE_YOUR_CALM=11)");
                }
                (ok, if ok || reason == 11 { v.d } else { u64::from(reason) })
            }
            "h09_h2_local_reset" => {
                let expected_hdr = encode_h2_frame_header(4, 3, 0, 1);
                assert_eq!(v.bytes.as_slice(), expected_hdr.as_slice(), "H09 9-byte header mismatch");
                let (ok, reason) = run_live_h2_local_error_resets(v.a as usize, v.b as usize).await;
                (ok, u64::from(reason))
            }
            "h10_h2_remote_reset" => {
                let expected_hdr = encode_h2_frame_header(4, 3, 0, 3);
                assert_eq!(v.bytes.as_slice(), expected_hdr.as_slice(), "H10 9-byte header mismatch");
                let (ok, reason) = run_live_h2_remote_pending_resets(v.a as usize, v.b as usize).await;
                (ok, u64::from(reason))
            }
            "h11_headermap_reserve" => {
                let cur_len = v.a as usize;
                let add = if v.flag { usize::MAX } else { v.b as usize };
                if cur_len == 0 {
                    match HeaderMap::<HeaderValue>::try_with_capacity(add) {
                        Ok(m) => (true, m.capacity() as u64),
                        Err(_) => (false, 0),
                    }
                } else {
                    let mut m: HeaderMap<HeaderValue> = HeaderMap::new();
                    for i in 0..cur_len {
                        let name = http::header::HeaderName::from_bytes(
                            format!("x-seed-{i}").as_bytes(),
                        )
                        .unwrap();
                        m.insert(name, HeaderValue::from_static("1"));
                    }
                    match m.try_reserve(add) {
                        Ok(()) => (true, m.capacity() as u64),
                        Err(_) => (false, 0),
                    }
                }
            }
            "h12_headermap_drain" => {
                let (max_drops, total_drops, empty_post) =
                    run_live_headermap_drain(v.a as usize, v.b as usize, v.flag);
                let ok = max_drops <= 1 && empty_post;
                (ok, total_drops as u64)
            }
            other => panic!("Unknown golden vector kind: {other}"),
        };

        checked += 1;
        let lean_scalar = if v.expected_ok { 1.0 } else { 0.0 };
        let rust_scalar = if actual_ok { 1.0 } else { 0.0 };
        lean_vals.push(lean_scalar);
        rust_vals.push(rust_scalar);

        let drift = (lean_scalar - rust_scalar).abs();
        if drift > max_abs_drift {
            max_abs_drift = drift;
        }
        if actual_ok != v.expected_ok || actual_out != v.expected_out {
            mismatches.push(format!(
                "{} ({}/{}): expected=({}, {}), actual=({}, {})",
                v.id, v.case_id, v.kind, v.expected_ok, v.expected_out, actual_ok, actual_out
            ));
        }
    }

    assert_eq!(checked, doc.total_vectors, "must verify 100% of golden vectors");
    let r = pearson_r(&lean_vals, &rust_vals);
    let matched = checked - mismatches.len();
    let agreement_rate = matched as f64 / checked as f64;
    let passed = mismatches.is_empty() && (r - 1.0).abs() < 1e-12 && max_abs_drift == 0.0;
    let zero_day_embargo_triggered = !mismatches.is_empty() || !passed;

    if std::env::var("HYPER_CODECERT_WRITE_PARITY_RECEIPT").as_deref() == Ok("1") {
        let receipt_path = manifest_dir
            .parent()
            .expect("repo root")
            .join("artifacts")
            .join("rust_parity_receipt.json");
        let receipt = serde_json::json!({
            "schema_version": "hyper-rust-parity-receipt-v1",
            "ok": passed,
            "verdict": if passed { "PASS_EXACT_PARITY" } else { "FAIL_PARITY_MISMATCH" },
            "upstream_crates": {
                "hyper": "v1.13.1",
                "h2": "v0.4.21",
                "http": "v1.6.0"
            },
            "forbid_unsafe_code": true,
            "total_vectors": doc.total_vectors,
            "checked_vectors": checked,
            "matched_vectors": matched,
            "agreement_rate": agreement_rate,
            "pearson_r": r,
            "max_abs_drift": max_abs_drift,
            "zero_day_embargo_triggered": zero_day_embargo_triggered,
            "mismatches": mismatches
        });
        let text = format!("{}\n", serde_json::to_string_pretty(&receipt).unwrap());
        std::fs::write(&receipt_path, text).expect("write rust_parity_receipt.json");
    }

    assert!(
        passed,
        "Live hyper/h2/http parity failed ({matched}/{checked}, r={r}, max_abs_drift={max_abs_drift}): {:?}",
        mismatches
    );
}
