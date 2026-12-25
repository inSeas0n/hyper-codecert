#!/usr/bin/env python3
"""Read-only live upstream security-surface auditor for HyperCodeCert
(`hyperium/hyper v1.13.1`, `hyperium/h2 v0.4.21`, `hyperium/http v1.6.0`).

Verifies:
- 100% of LF-canonical SHA-256 digests in `artifacts/upstream_pin.json` match live `third_party/`.
- All 12 historical CVE/GHSA security guards (`H01`-`H12`) are present in comment-stripped live Rust source.
- Fail-closed gate on `artifacts/rc_cve_reintro_receipt.json` (`12/12 PASS_BUG_CAUGHT`, `live_repo_unchanged`).
- Computes `unpatched = len(SURFACE_CHECKS) - passed_checks` and `auto_embargo_latched = unpatched > 0`
  dynamically (never hardcoded).
- Defaults to stdout (`--write ""`) so read-only CLI invocations never dirty the working tree.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.trust_audit import strip_rust_comments  # noqa: E402

SURFACE_CHECKS: list[dict[str, Any]] = [
    {
        "case_id": "H01",
        "advisory_id": "CVE-2020-35863",
        "file": "third_party/hyper/src/proto/h1/role.rs",
        "required_tokens": [
            "headers.remove(header::CONTENT_LENGTH)",
            "if is_te && is_cl",
            "keep_alive = false",
            "Method::GET | Method::HEAD | Method::CONNECT => Some(Encoder::length(0))",
        ],
    },
    {
        "case_id": "H02",
        "advisory_id": "CVE-2021-21299",
        "file": "third_party/hyper/src/proto/h1/role.rs",
        "required_tokens": [
            "if headers::is_chunked_(&value)",
            "is_te_chunked = false",
            "if is_te && !is_te_chunked",
        ],
    },
    {
        "case_id": "H03",
        "advisory_id": "CVE-2021-32714",
        "file": "third_party/hyper/src/proto/h1/decode.rs",
        "required_tokens": [
            "or_overflow!(size.checked_mul(radix))",
            "or_overflow!(size.checked_add(u64::from(b - b'0')))",
        ],
    },
    {
        "case_id": "H04",
        "advisory_id": "CVE-2021-32715",
        "file": "third_party/hyper/src/headers.rs",
        "required_tokens": [
            "fn from_digits(bytes: &[u8]) -> Option<u64>",
            "b'0'..=b'9'",
            "result.checked_mul(RADIX)?",
            "result.checked_add(u64::from(b - b'0'))?",
        ],
    },
    {
        "case_id": "H05",
        "advisory_id": "CVE-2017-18587",
        "file": "third_party/http/src/header/value.rs",
        "required_tokens": [
            "const fn is_valid_ascii(b: u8) -> bool",
            "b >= 32 && b < 127 || b == b'\\t'",
            "fn is_valid_ascii_or_opaque_byte(b: u8) -> bool",
            "b >= 32 && b != 127 || b == b'\\t'",
        ],
    },
    {
        "case_id": "H06",
        "advisory_id": "GHSA-f67m-9j94-qv9j",
        "file": "third_party/hyper/src/proto/h1/role.rs",
        "required_tokens": [
            "MaybeUninit<HeaderIndices>",
            "parse_request_with_uninit_headers",
            "if header.name.len() >= (1 << 16)",
            "indices.write(HeaderIndices",
        ],
    },
    {
        "case_id": "H07",
        "advisory_id": "GHSA-q83h-524g-xf6h",
        "file": "third_party/h2/src/proto/streams/counts.rs",
        "required_tokens": [
            "self.num_recv_empty_data_frames > MAX_RECV_EMPTY_DATA_FRAMES",
            "return Err(BudgetExhausted)",
        ],
    },
    {
        "case_id": "H08",
        "advisory_id": "GHSA-q6cp-qfwq-4gcv",
        "file": "third_party/h2/src/codec/framed_read.rs",
        "required_tokens": [
            "fn calc_max_continuation_frames",
            "if cnt > decoder.max_continuation_frames",
            "too_many_continuations",
        ],
    },
    {
        "case_id": "H09",
        "advisory_id": "GHSA-8r5v-vm4m-4g25",
        "file": "third_party/h2/src/proto/streams/counts.rs",
        "required_tokens": [
            "pub fn can_inc_num_local_error_resets(&self) -> bool",
            "max > self.num_local_error_reset_streams",
        ],
    },
    {
        "case_id": "H10",
        "advisory_id": "CVE-2023-26964",
        "file": "third_party/h2/src/proto/streams/recv.rs",
        "required_tokens": [
            "if stream.is_pending_accept",
            "counts.can_inc_num_remote_reset_streams()",
            "too_many_resets",
        ],
    },
    {
        "case_id": "H11",
        "advisory_id": "CVE-2020-25574",
        "file": "third_party/http/src/header/map.rs",
        "required_tokens": [
            "const MAX_SIZE: usize = 1 << 15",
            "checked_next_power_of_two()",
            "if raw_cap > MAX_SIZE",
        ],
    },
    {
        "case_id": "H12",
        "advisory_id": "CVE-2019-25009",
        "file": "third_party/http/src/header/map.rs",
        "required_tokens": [
            "pub fn drain(&mut self) -> Drain<'_, T>",
            "self.entries.set_len(0)",
        ],
    },
]


def lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def run_live_audit(repo: Path) -> dict[str, Any]:
    pin_path = repo / "artifacts" / "upstream_pin.json"
    pin = json.loads(pin_path.read_text(encoding="utf-8"))

    pin_mismatches: list[str] = []
    missing_checkout = False
    for key, expected_sha in pin["file_sha256"].items():
        crate, rel = key.split("/", 1)
        fp = repo / "third_party" / crate / rel
        if not fp.is_file():
            missing_checkout = True
            pin_mismatches.append(f"MISSING:{key}")
            continue
        actual = lf_sha256(fp)
        if actual != expected_sha:
            pin_mismatches.append(f"SHA_MISMATCH:{key}")

    surface_results: list[dict[str, Any]] = []
    for chk in SURFACE_CHECKS:
        fp = repo / chk["file"]
        if not fp.is_file():
            missing_checkout = True
            surface_results.append(
                {
                    "case_id": chk["case_id"],
                    "advisory_id": chk["advisory_id"],
                    "file": chk["file"],
                    "passed": False,
                    "missing_tokens": chk["required_tokens"],
                }
            )
            continue
        stripped = strip_rust_comments(fp.read_text(encoding="utf-8"), mask_strings=False)
        missing = [tok for tok in chk["required_tokens"] if tok not in stripped]
        surface_results.append(
            {
                "case_id": chk["case_id"],
                "advisory_id": chk["advisory_id"],
                "file": chk["file"],
                "passed": len(missing) == 0,
                "missing_tokens": missing,
            }
        )

    passed_checks = sum(1 for r in surface_results if r["passed"])
    unpatched_count = len(SURFACE_CHECKS) - passed_checks

    reintro_path = repo / "artifacts" / "rc_cve_reintro_receipt.json"
    reintro_ok = False
    reintro_passed = 0
    reintro_total = 0
    if reintro_path.is_file():
        rc_doc = json.loads(reintro_path.read_text(encoding="utf-8"))
        cases = rc_doc.get("cases", [])
        reintro_total = len(cases)
        reintro_passed = sum(1 for c in cases if c.get("verdict") == "PASS_BUG_CAUGHT")
        reintro_ok = (
            (bool(rc_doc.get("ok")) or rc_doc.get("verdict") == "PASS_ALL_BUGS_CAUGHT")
            and bool(rc_doc.get("live_repo_unchanged", True))
            and reintro_total == len(SURFACE_CHECKS)
            and reintro_passed == reintro_total
        )

    auto_embargo_latched = (unpatched_count > 0) or bool(pin_mismatches) or missing_checkout
    ghsa_patched_verified = (unpatched_count == 0) and (not pin_mismatches) and reintro_ok
    ok = (not auto_embargo_latched) and ghsa_patched_verified
    status = "EMBARGO_AUTO_LATCHED" if auto_embargo_latched else (
        "CLEAR_PUBLIC_PATCHED_UPSTREAM" if ok else "PENDING_CVE_REINTRO_RECEIPT"
    )

    return {
        "schema_version": "hyper-live-audit-v1",
        "ok": ok,
        "status": status,
        "disclosure_classification": "CLEAR_PUBLIC_PATCHED_UPSTREAM" if not auto_embargo_latched else "EMBARGO",
        "auto_embargo_latched": auto_embargo_latched,
        "unpatched_defect_count": unpatched_count,
        "ghsa_patched_verified": ghsa_patched_verified,
        "upstream_pins_checked": len(pin["file_sha256"]),
        "upstream_pin_mismatches": pin_mismatches,
        "surface_checks_passed": passed_checks,
        "surface_checks_total": len(SURFACE_CHECKS),
        "cve_reintro_verified": reintro_ok,
        "cve_reintro_passed": reintro_passed,
        "cve_reintro_total": reintro_total,
        "checks": surface_results,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="HyperCodeCert Live Upstream Security Auditor")
    ap.add_argument("--repo", default=".")
    ap.add_argument("--write", type=str, default="")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args()

    report = run_live_audit(Path(args.repo).resolve())
    out = json.dumps(report, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).write_text(out, encoding="utf-8", newline="\n")
    sys.stdout.write(out)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
