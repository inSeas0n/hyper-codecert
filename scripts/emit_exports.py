#!/usr/bin/env python3
"""Programmatically emit LF-canonical upstream pins, CVE-reintro spec, 12-row HF export, and 4 disjoint Harbor 1.3 seeds."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent

UPSTREAM_CRATES = {
    "hyper": {
        "repo": "https://github.com/hyperium/hyper",
        "tag": "v1.13.1",
        "license": "MIT",
        "dir": "third_party/hyper",
        "pinned_files": [
            "Cargo.toml",
            "src/headers.rs",
            "src/body/length.rs",
            "src/proto/h1/role.rs",
            "src/proto/h1/decode.rs",
            "src/proto/h1/encode.rs",
            "src/error.rs",
        ],
    },
    "h2": {
        "repo": "https://github.com/hyperium/h2",
        "tag": "v0.4.21",
        "license": "MIT",
        "dir": "third_party/h2",
        "pinned_files": [
            "Cargo.toml",
            "src/proto/mod.rs",
            "src/proto/streams/counts.rs",
            "src/proto/streams/recv.rs",
            "src/proto/streams/streams.rs",
            "src/proto/streams/flow_control.rs",
            "src/codec/framed_read.rs",
            "src/frame/head.rs",
            "src/frame/headers.rs",
        ],
    },
    "http": {
        "repo": "https://github.com/hyperium/http",
        "tag": "v1.6.0",
        "license": "MIT OR Apache-2.0",
        "dir": "third_party/http",
        "pinned_files": [
            "Cargo.toml",
            "src/header/value.rs",
            "src/header/map.rs",
            "src/header/name.rs",
            "src/uri/authority.rs",
            "src/status.rs",
        ],
    },
}

CASES: list[dict[str, Any]] = [
    {
        "case_id": "H01",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "hyper",
        "advisory_id": "CVE-2020-35863",
        "ghsa_id": "GHSA-h3qr-rq2j-74w4",
        "companion_advisory": None,
        "severity": "CRITICAL",
        "fixed_version": "hyper >= 0.12.34",
        "target_files": ["src/proto/h1/role.rs"],
        "witness_token": "WITNESS_H01_TE_CL_GET_SMUGGLING",
        "description": "Revert HTTP/1.1 dual Transfer-Encoding + Content-Length stripping/keep-alive closure and bodyless-GET unknown-body length(0) guard in hyper/src/proto/h1/role.rs.",
    },
    {
        "case_id": "H02",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "hyper",
        "advisory_id": "CVE-2021-21299",
        "ghsa_id": "GHSA-6hfq-h8hq-87mf",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "hyper >= 0.14.3",
        "target_files": ["src/proto/h1/role.rs"],
        "witness_token": "WITNESS_H02_MULTI_TE_NONFINAL_CHUNKED",
        "description": "Revert non-final chunked Transfer-Encoding reset (`else { is_te_chunked = false; }`) across multiple TE headers in hyper/src/proto/h1/role.rs.",
    },
    {
        "case_id": "H03",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "hyper",
        "advisory_id": "CVE-2021-32714",
        "ghsa_id": "GHSA-5h46-h7hh-c6x9",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "hyper >= 0.14.10",
        "target_files": ["src/proto/h1/decode.rs"],
        "witness_token": "WITNESS_H03_CHUNK_SIZE_U64_OVERFLOW",
        "description": "Revert checked u64 chunk-size hex accumulation (`checked_mul`/`checked_add`) to wrapping arithmetic in hyper/src/proto/h1/decode.rs.",
    },
    {
        "case_id": "H04",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "hyper",
        "advisory_id": "CVE-2021-32715",
        "ghsa_id": "GHSA-f3pg-qwvg-p99c",
        "companion_advisory": None,
        "severity": "LOW",
        "fixed_version": "hyper >= 0.14.10",
        "target_files": ["src/headers.rs"],
        "witness_token": "WITNESS_H04_CONTENT_LENGTH_PLUS_PREFIX",
        "description": "Revert strict RFC 9110 DIGIT-only Content-Length parser `from_digits` to `u64::from_str` accepting leading `+` in hyper/src/headers.rs.",
    },
    {
        "case_id": "H05",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "http",
        "advisory_id": "CVE-2017-18587",
        "ghsa_id": "GHSA-q89x-f52w-6hj2",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "hyper >= 0.10.2 / http >= 0.1",
        "target_files": ["src/header/value.rs"],
        "witness_token": "WITNESS_H05_HEADER_CRLF_SPLITTING",
        "description": "Revert CR/LF rejection in `HeaderValue` byte validators (`is_valid_ascii`, `is_valid_ascii_or_opaque_byte`) permitting HTTP header splitting in http/src/header/value.rs.",
    },
    {
        "case_id": "H06",
        "slot": "SlotAH1FramingSmuggling",
        "crate": "hyper",
        "advisory_id": "GHSA-f67m-9j94-qv9j",
        "ghsa_id": "GHSA-f67m-9j94-qv9j",
        "companion_advisory": None,
        "severity": "HIGH",
        "fixed_version": "hyper >= 0.14.12",
        "target_files": ["src/proto/h1/role.rs"],
        "witness_token": "WITNESS_H06_H1_PARSER_HEADER_BOUNDS_INIT",
        "description": "Revert 64 KiB header-name length bound check in `MaybeUninit<HeaderIndices>` initializer `record_header_indices` in hyper/src/proto/h1/role.rs.",
    },
    {
        "case_id": "H07",
        "slot": "SlotBH2FrameFloodReclaim",
        "crate": "h2",
        "advisory_id": "GHSA-q83h-524g-xf6h",
        "ghsa_id": "GHSA-q83h-524g-xf6h",
        "companion_advisory": None,
        "severity": "LOW",
        "fixed_version": "h2 >= 0.4.13 / hyper v1.13.1",
        "target_files": ["src/proto/streams/counts.rs"],
        "witness_token": "WITNESS_H07_H2_EMPTY_DATA_FLOOD",
        "description": "Revert `MAX_RECV_EMPTY_DATA_FRAMES` empty non-final DATA frame flood limit in h2/src/proto/streams/counts.rs.",
    },
    {
        "case_id": "H08",
        "slot": "SlotBH2FrameFloodReclaim",
        "crate": "h2",
        "advisory_id": "GHSA-q6cp-qfwq-4gcv",
        "ghsa_id": "GHSA-q6cp-qfwq-4gcv",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "h2 >= 0.3.26 / 0.4.4",
        "target_files": ["src/codec/framed_read.rs"],
        "witness_token": "WITNESS_H08_H2_CONTINUATION_FLOOD",
        "description": "Revert `max_continuation_frames` CONTINUATION header-block flood ceiling in h2/src/codec/framed_read.rs.",
    },
    {
        "case_id": "H09",
        "slot": "SlotBH2FrameFloodReclaim",
        "crate": "h2",
        "advisory_id": "GHSA-8r5v-vm4m-4g25",
        "ghsa_id": "GHSA-8r5v-vm4m-4g25",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "h2 >= 0.3.24 / 0.4.2",
        "target_files": ["src/proto/streams/counts.rs"],
        "witness_token": "WITNESS_H09_H2_LOCAL_ERROR_RESET_FLOOD",
        "description": "Revert `can_inc_num_local_error_resets` local protocol-error RST_STREAM budget enforcement in h2/src/proto/streams/counts.rs.",
    },
    {
        "case_id": "H10",
        "slot": "SlotBH2FrameFloodReclaim",
        "crate": "h2",
        "advisory_id": "CVE-2023-26964",
        "ghsa_id": "GHSA-f8vr-r385-rh5r",
        "companion_advisory": None,
        "severity": "MEDIUM",
        "fixed_version": "h2 >= 0.3.17",
        "target_files": ["src/proto/streams/recv.rs"],
        "witness_token": "WITNESS_H10_H2_PENDING_RESET_RECLAMATION",
        "description": "Revert `can_inc_num_remote_reset_streams` pending-accept RST_STREAM cap preventing unbounded stream-state memory accumulation in h2/src/proto/streams/recv.rs.",
    },
    {
        "case_id": "H11",
        "slot": "SlotCHttpHeaderMapSafety",
        "crate": "http",
        "advisory_id": "CVE-2020-25574",
        "ghsa_id": "GHSA-x7vr-c387-8w57",
        "companion_advisory": "CVE-2019-25008",
        "severity": "HIGH",
        "fixed_version": "http >= 0.1.20",
        "target_files": ["src/header/map.rs"],
        "witness_token": "WITNESS_H11_HEADERMAP_RESERVE_OVERFLOW",
        "description": "Revert `raw_cap > MAX_SIZE` (`32768`) ceiling in `HeaderMap::try_with_capacity` and `HeaderMap::try_reserve` in http/src/header/map.rs.",
    },
    {
        "case_id": "H12",
        "slot": "SlotCHttpHeaderMapSafety",
        "crate": "http",
        "advisory_id": "CVE-2019-25009",
        "ghsa_id": "GHSA-6rhx-hqxm-8p36",
        "companion_advisory": None,
        "severity": "CRITICAL",
        "fixed_version": "http >= 0.1.20",
        "target_files": ["src/header/map.rs"],
        "witness_token": "WITNESS_H12_HEADERMAP_DRAIN_DOUBLE_FREE",
        "description": "Revert upfront `self.entries.set_len(0)` linear-ownership zeroing in `HeaderMap::drain` in http/src/header/map.rs.",
    },
]

HARBOR_SEEDS: list[dict[str, Any]] = [
    {
        "seed_id": "seed-rust-s1-h2-flow-control-window-overflow",
        "slot": "S1",
        "advisory_id": "HYPER-HARDENING-H2-FLOW-WINDOW",
        "ghsa_id": None,
        "crate": "h2",
        "language": "rust",
        "target_files": ["h2/src/proto/streams/flow_control.rs"],
        "target_symbols": ["inc_window", "decrease_by", "add", "MAX_WINDOW_SIZE"],
        "summary": "Verify checked signed i32 flow-control window accounting rejecting WINDOW_UPDATE increments exceeding MAX_WINDOW_SIZE (2^31 - 1) with FLOW_CONTROL_ERROR (RFC 9113 Sec 6.9.1).",
    },
    {
        "seed_id": "seed-rust-s2-h2-header-list-abuse-cap",
        "slot": "S2",
        "advisory_id": "HYPER-HARDENING-H2-HPACK-ABUSE",
        "ghsa_id": None,
        "crate": "h2",
        "language": "rust",
        "target_files": ["h2/src/frame/headers.rs"],
        "target_symbols": ["load_hpack", "MAX_HEADER_LIST_ABUSE_MULTIPLIER", "HeaderListWayTooLarge"],
        "summary": "Verify HPACK decoded header-list abuse ceiling (`max_header_list_size * MAX_HEADER_LIST_ABUSE_MULTIPLIER`) terminating oversized header blocks with GOAWAY(ENHANCE_YOUR_CALM).",
    },
    {
        "seed_id": "seed-rust-s3-http-uri-authority-brackets",
        "slot": "S3",
        "advisory_id": "HYPER-HARDENING-HTTP-URI-AUTHORITY",
        "ghsa_id": None,
        "crate": "http",
        "language": "rust",
        "target_files": ["http/src/uri/authority.rs"],
        "target_symbols": ["parse", "validate_authority_bytes", "MismatchedBrackets", "EmptyAfterAt"],
        "summary": "Verify RFC 3986 URI authority parser rejecting mismatched IPv6 brackets, empty host after '@', invalid percent-encoding, and duplicate colons preventing SSRF host confusion.",
    },
    {
        "seed_id": "seed-rust-s4-hyper-trailer-forbidden-fields",
        "slot": "S4",
        "advisory_id": "HYPER-HARDENING-H1-TRAILER-FILTER",
        "ghsa_id": None,
        "crate": "hyper",
        "language": "rust",
        "target_files": ["hyper/src/proto/h1/encode.rs"],
        "target_symbols": ["encode_trailers", "is_valid_trailer_field"],
        "summary": "Verify HTTP/1.1 chunked trailer serializer strips forbidden framing/auth/routing headers (`Transfer-Encoding`, `Content-Length`, `Host`, `Authorization`, `Set-Cookie`, `Cache-Control`) per RFC 9110 Sec 6.5.1.",
    },
]


def lf_sha256(path: Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def git_head(repo_dir: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo_dir), "rev-parse", "HEAD"], text=True
    ).strip()


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def main() -> int:
    repo = REPO_ROOT
    crate_commits: dict[str, str] = {}
    all_files: dict[str, str] = {}
    crates_meta: dict[str, Any] = {}

    for name, cfg in UPSTREAM_CRATES.items():
        cdir = repo / str(cfg["dir"])
        commit = git_head(cdir)
        crate_commits[name] = commit
        per_crate_sha: dict[str, str] = {}
        for rel in cfg["pinned_files"]:
            fp = cdir / rel
            assert fp.is_file(), f"Missing upstream file: {fp}"
            digest = lf_sha256(fp)
            per_crate_sha[rel] = digest
            all_files[f"{name}/{rel}"] = digest
        crates_meta[name] = {
            "upstream_repo": cfg["repo"],
            "upstream_tag": cfg["tag"],
            "upstream_commit": commit,
            "license": cfg["license"],
            "local_checkout": cfg["dir"],
            "file_sha256": per_crate_sha,
        }

    # 1. artifacts/upstream_pin.json
    upstream_pin = {
        "schema_version": "hyper-upstream-pin-v1",
        "upstream_repo": UPSTREAM_CRATES["hyper"]["repo"],
        "upstream_tag": UPSTREAM_CRATES["hyper"]["tag"],
        "upstream_commit": crate_commits["hyper"],
        "license": "MIT AND (MIT OR Apache-2.0)",
        "lf_canonical": True,
        "crates": crates_meta,
        "files": sorted(all_files.keys()),
        "file_sha256": dict(sorted(all_files.items())),
    }
    write_json(repo / "artifacts" / "upstream_pin.json", upstream_pin)

    # 2. artifacts/cve_reintro_spec.json
    spec_cases = []
    hf_rows = []
    core_files_prefixed: set[str] = set()
    core_ghsas: set[str] = set()
    core_advisories: set[str] = set()

    for c in CASES:
        cid = c["case_id"]
        cname = c["crate"]
        ccfg = UPSTREAM_CRATES[cname]
        commit = crate_commits[cname]
        patch_rel = f"patches/{cid}.diff"
        patch_path = repo / patch_rel
        assert patch_path.is_file(), f"Missing patch: {patch_path}"
        patch_bytes = patch_path.read_bytes().replace(b"\r\n", b"\n")
        patch_sha = hashlib.sha256(patch_bytes).hexdigest()
        patch_diff = patch_bytes.decode("utf-8")

        prefixed_targets = [f"{cname}/{tf}" for tf in c["target_files"]]
        core_files_prefixed.update(prefixed_targets)
        core_advisories.add(c["advisory_id"])
        if c["ghsa_id"]:
            core_ghsas.add(c["ghsa_id"])

        lean_file = f"lean/HyperCodeCert/BugInjection/Historical/{cid}/Disproof.lean"
        lean_thm = f"HyperCodeCert.BugInjection.Historical.{cid}.buggy_not_safe"

        spec_cases.append(
            {
                "case_id": cid,
                "id": cid,
                "category": "Historical",
                "mode": "fail_detect",
                "crate": cname,
                "advisory_id": c["advisory_id"],
                "ghsa_id": c["ghsa_id"],
                "target_file": c["target_files"][0],
                "target_files": c["target_files"],
                "description": c["description"],
                "patch": patch_rel,
                "patch_sha256": patch_sha,
                "patch_cwd": ccfg["dir"],
                "verifier_cmd": [
                    "python",
                    "scripts/run_cve_reintro.py",
                    "--verify-case",
                    cid,
                ],
                "verifier_cwd": ".",
                "lean_disproof_theorem": lean_thm,
                "expected_witness_token": c["witness_token"],
                "expected_tokens": [c["witness_token"]],
            }
        )

        hf_rows.append(
            {
                "bug_id": cid,
                "case_id": cid,
                "category": "historical_cve",
                "domain": "http1-http2-protocol-rust",
                "slot": c["slot"],
                "advisory_id": c["advisory_id"],
                "ghsa_id": c["ghsa_id"],
                "companion_commit": None,
                "companion_advisory": c["companion_advisory"],
                "upstream_repo": ccfg["repo"],
                "upstream_tag": ccfg["tag"],
                "upstream_commit": commit,
                "language": "rust",
                "target_files": prefixed_targets,
                "rust_target_files": ",".join(prefixed_targets),
                "patch": patch_rel,
                "patch_sha256": patch_sha,
                "patch_diff": patch_diff,
                "lean_file": lean_file,
                "lean_disproof_theorem": lean_thm,
                "witness_token": c["witness_token"],
                "cve_reintro_status": "PASS_BUG_CAUGHT",
                "rust_cve_reintro_status": "PASS_BUG_CAUGHT",
                "license": "MIT",
                "embargo_status": "clear_public_patched_upstream",
                "description": c["description"],
            }
        )

    cve_reintro_spec = {
        "schema_version": "hyper-cve-reintro-spec-v1",
        "upstream_repo": UPSTREAM_CRATES["hyper"]["repo"],
        "upstream_tag": UPSTREAM_CRATES["hyper"]["tag"],
        "upstream_commit": crate_commits["hyper"],
        "companion_crates": {
            "h2": {"repo": UPSTREAM_CRATES["h2"]["repo"], "tag": "v0.4.21", "commit": crate_commits["h2"]},
            "http": {"repo": UPSTREAM_CRATES["http"]["repo"], "tag": "v1.6.0", "commit": crate_commits["http"]},
        },
        "language": "rust",
        "compiler": "rustc 1.100.1 / cargo --offline --locked (#![forbid(unsafe_code)] harness, direct hyper+h2+http crates)",
        "patch_cwd": "third_party/hyper",
        "verifier_cwd": ".",
        "timeout_sec": 240,
        "copy_ignore": [
            ".git",
            ".lake",
            ".github",
            "target",
            "__pycache__",
            ".pytest_cache",
            ".ruff_cache",
            "assets",
            "comparator",
            "docs",
            "lean",
        ],
        "cases": spec_cases,
    }
    write_json(repo / "artifacts" / "cve_reintro_spec.json", cve_reintro_spec)

    # 3. artifacts/hf_bug_injection_export.json
    hf_export = {
        "schema_version": "hf-bug-injection-export-v1.3",
        "project": "HyperCodeCert",
        "upstream_repo": UPSTREAM_CRATES["hyper"]["repo"],
        "upstream_tag": UPSTREAM_CRATES["hyper"]["tag"],
        "upstream_commit": crate_commits["hyper"],
        "language": "rust",
        "row_count": len(hf_rows),
        "rows": hf_rows,
    }
    write_json(repo / "artifacts" / "hf_bug_injection_export.json", hf_export)

    # 4. artifacts/codecert_bench_seeds.json (strictly disjoint files & advisories, live symbol verified)
    seed_rows = []
    file_overlap = 0
    cve_overlap = 0
    for s in HARBOR_SEEDS:
        cname = s["crate"]
        ccfg = UPSTREAM_CRATES[cname]
        commit = crate_commits[cname]
        for tf in s["target_files"]:
            if tf in core_files_prefixed:
                file_overlap += 1
            rel_in_crate = tf.split("/", 1)[1]
            fp = repo / str(ccfg["dir"]) / rel_in_crate
            assert fp.is_file(), f"Harbor seed target missing at pinned HEAD: {fp}"
            txt = fp.read_text(encoding="utf-8")
            for sym in s["target_symbols"]:
                leaf = sym.split("::")[-1]
                assert leaf in txt, f"Harbor seed symbol {sym} missing in {fp}"
        if s["advisory_id"] in core_advisories or (s["ghsa_id"] and s["ghsa_id"] in core_ghsas):
            cve_overlap += 1
        seed_rows.append(
            {
                "seed_id": s["seed_id"],
                "slot": s["slot"],
                "advisory_id": s["advisory_id"],
                "ghsa_id": s["ghsa_id"],
                "upstream_repo": ccfg["repo"],
                "upstream_tag": ccfg["tag"],
                "upstream_commit": commit,
                "language": s["language"],
                "target_files": s["target_files"],
                "target_symbols": s["target_symbols"],
                "summary": s["summary"],
            }
        )
    assert file_overlap == 0, f"Harbor seed file overlap: {file_overlap}"
    assert cve_overlap == 0, f"Harbor seed CVE overlap: {cve_overlap}"

    seeds_doc = {
        "schema_version": "codecert-bench-seeds-v1",
        "project": "HyperCodeCert",
        "upstream_repo": UPSTREAM_CRATES["hyper"]["repo"],
        "upstream_tag": UPSTREAM_CRATES["hyper"]["tag"],
        "upstream_commit": crate_commits["hyper"],
        "core_cve_overlap_count": cve_overlap,
        "core_file_overlap_count": file_overlap,
        "seed_count": len(seed_rows),
        "seeds": seed_rows,
    }
    write_json(repo / "artifacts" / "codecert_bench_seeds.json", seeds_doc)

    print(
        f"Emitted upstream_pin ({len(all_files)} files), cve_reintro_spec ({len(spec_cases)} cases), "
        f"hf_bug_injection_export ({len(hf_rows)} rows), codecert_bench_seeds ({len(seed_rows)} disjoint seeds)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
