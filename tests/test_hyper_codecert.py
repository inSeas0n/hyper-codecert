#!/usr/bin/env python3
"""Comprehensive fail-closed pytest suite for HyperCodeCert
(`hyperium/hyper v1.13.1` + `hyperium/h2 v0.4.21` + `hyperium/http v1.6.0`).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.audit_live_hyper import SURFACE_CHECKS, run_live_audit  # noqa: E402
from scripts.build_comparator import collect_file_sha256, compute_comparator_hash  # noqa: E402
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402
from scripts.verify_all import (  # noqa: E402
    EXPECTED_CHALLENGE_EXAMPLES,
    EXPECTED_CHALLENGE_PINS,
    EXPECTED_CHALLENGE_PROPEXT,
    EXPECTED_CHALLENGE_ZERO,
    EXPECTED_CORE_BYTES,
    EXPECTED_CORE_COMMIT,
    EXPECTED_CORE_SHA256,
    EXPECTED_CORE_VERSION,
    EXPECTED_GOLDEN_SHA256,
    EXPECTED_MODULE_AXIOMS,
    EXPECTED_PER_CASE_VECTORS,
    EXPECTED_TOTAL_ACCEPT,
    EXPECTED_TOTAL_REJECT,
    EXPECTED_TOTAL_VECTORS,
    EXPECTED_UPSTREAM_CRATES,
    EXPECTED_UPSTREAM_PIN_COUNT,
    EXPECTED_VERIFY_AXIOMS_PROPEXT,
    EXPECTED_VERIFY_AXIOMS_TOTAL,
    EXPECTED_VERIFY_AXIOMS_ZERO,
    FORBIDDEN_LABELS,
    HOST_LEAK_RE,
    SKIP_DIRS,
    TEXT_EXTS,
    base_env,
    classify_axiom_bucket,
    sha256_lf,
)

# Strictly verified SHIPPED_ZENODO slugs plus hyper-codecert itself
ALLOWED_PUBLIC_CODECERT_SLUGS = {
    "hyper-codecert",
    "libcrux-codecert",
    "wasmtime-codecert",
    "rustls-codecert",
    "pingora-codecert",
    "russh-codecert",
    "undici-codecert",
}
CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")
GHSA_RE = re.compile(r"^GHSA-[a-z0-9]{4}-[a-z0-9]{4}-[a-z0-9]{4}$")
REPORT_LEAN_THM_RE = re.compile(
    r"`(HyperCodeCert\.(?:Proofs|BugInjection|Spec\.VectorSchema)\.(?:[A-Z][A-Za-z0-9_]*\.)*[a-z][A-Za-z0-9_']*)`"
)


def test_upstream_pin_all_22_files_lf_canonical() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["lf_canonical"] is True
    assert pin["upstream_tag"] == EXPECTED_UPSTREAM_CRATES["hyper"]["tag"]
    assert pin["upstream_commit"] == EXPECTED_UPSTREAM_CRATES["hyper"]["commit"]
    assert len(pin["files"]) == EXPECTED_UPSTREAM_PIN_COUNT
    assert len(pin["file_sha256"]) == EXPECTED_UPSTREAM_PIN_COUNT

    for cname, cfg in EXPECTED_UPSTREAM_CRATES.items():
        cmeta = pin["crates"][cname]
        assert cmeta["upstream_repo"] == cfg["repo"]
        assert cmeta["upstream_tag"] == cfg["tag"]
        assert cmeta["upstream_commit"] == cfg["commit"]
        assert cmeta["license"] == cfg["license"]

    for rel_key, exp_sha in pin["file_sha256"].items():
        assert re.fullmatch(r"[0-9a-f]{64}", exp_sha), f"Malformed SHA-256 for {rel_key}"
        cname, rel = rel_key.split("/", 1)
        assert pin["crates"][cname]["file_sha256"][rel] == exp_sha
        fp = REPO_ROOT / "third_party" / cname / rel
        if (REPO_ROOT / "third_party" / cname).is_dir():
            assert fp.is_file(), f"Missing pinned upstream file: {rel_key}"
            got_sha, _ = sha256_lf(fp)
            assert got_sha == exp_sha, f"LF SHA-256 drift on {rel_key}"


def test_constellation_core_pin_v1_5_0_verbatim() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["package"] == "ConstellationCore"
    assert pin["version"] == EXPECTED_CORE_VERSION
    assert pin["tag_commit"] == EXPECTED_CORE_COMMIT
    assert pin["bytes"] == EXPECTED_CORE_BYTES
    assert pin["sha256"] == EXPECTED_CORE_SHA256
    assert len(pin["pillars_consumed"]) == 6

    vpath = REPO_ROOT / pin["vendored_path"]
    raw = vpath.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == EXPECTED_CORE_BYTES
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA256


def test_golden_vectors_156_and_lean_bit_exact_replay() -> None:
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    raw = gv_path.read_bytes()
    assert b"\r\n" not in raw
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_GOLDEN_SHA256

    data = json.loads(raw.decode("utf-8"))
    assert data["total_vectors"] == EXPECTED_TOTAL_VECTORS
    rows = data["vectors"]
    assert len(rows) == EXPECTED_TOTAL_VECTORS

    counts: dict[str, dict[str, int]] = {}
    for row in rows:
        cid = row["case_id"]
        d = counts.setdefault(cid, {"total": 0, "accept": 0, "reject": 0})
        d["total"] += 1
        if row["expected_ok"]:
            d["accept"] += 1
        else:
            d["reject"] += 1
    assert counts == EXPECTED_PER_CASE_VECTORS
    assert sum(d["accept"] for d in counts.values()) == EXPECTED_TOTAL_ACCEPT
    assert sum(d["reject"] for d in counts.values()) == EXPECTED_TOTAL_REJECT

    exe = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / (
        "emit_golden_vectors.exe" if os.name == "nt" else "emit_golden_vectors"
    )
    assert exe.is_file(), f"Missing built Lean binary {exe}"
    proc = subprocess.run(
        [str(exe), "--stdout"],
        cwd=str(REPO_ROOT / "lean"),
        capture_output=True,
        env=base_env(),
        check=False,
    )
    assert proc.returncode == 0, f"emit_golden_vectors --stdout failed: {proc.stderr.decode('utf-8', 'replace')}"
    assert proc.stdout == raw


def test_rust_parity_receipt_156_of_156() -> None:
    rep = json.loads((REPO_ROOT / "artifacts" / "rust_parity_receipt.json").read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["verdict"] == "PASS_EXACT_PARITY"
    assert rep["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert rep["checked_vectors"] == EXPECTED_TOTAL_VECTORS
    assert rep["matched_vectors"] == EXPECTED_TOTAL_VECTORS
    assert float(rep["agreement_rate"]) == 1.0
    assert float(rep["pearson_r"]) == 1.0
    assert float(rep["max_abs_drift"]) == 0.0
    assert rep["forbid_unsafe_code"] is True
    assert rep["zero_day_embargo_triggered"] is False
    assert rep["mismatches"] == []
    assert rep["upstream_crates"] == {
        "hyper": "v1.13.1",
        "h2": "v0.4.21",
        "http": "v1.6.0",
    }


def test_cve_reintro_patches_git_apply_and_receipt() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    assert spec["upstream_tag"] == EXPECTED_UPSTREAM_CRATES["hyper"]["tag"]
    assert spec["upstream_commit"] == EXPECTED_UPSTREAM_CRATES["hyper"]["commit"]
    assert len(spec["cases"]) == 12
    assert "tests" not in spec.get("copy_ignore", [])

    for idx, case in enumerate(spec["cases"], start=1):
        cid = f"H{idx:02d}"
        assert case["case_id"] == cid
        assert case["verifier_cmd"] == ["python", "scripts/run_cve_reintro.py", "--verify-case", cid]
        pp = REPO_ROOT / case["patch"]
        assert pp.is_file()
        raw = pp.read_bytes()
        assert b"\r\n" not in raw
        assert hashlib.sha256(raw).hexdigest() == case["patch_sha256"]
        up_dir = REPO_ROOT / case["patch_cwd"]
        if up_dir.is_dir():
            chk = subprocess.run(
                ["git", "apply", "--check", str(pp.resolve())],
                cwd=str(up_dir),
                capture_output=True,
                text=True,
                env=base_env(),
                check=False,
            )
            assert chk.returncode == 0, f"git apply --check failed on {cid}: {chk.stderr}"

    rec = json.loads((REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    assert rec["repo_root"] == "."
    assert rec["total_cases"] == 12
    assert rec["passed_cases"] == 12
    assert rec["live_repo_unchanged"] is True
    assert rec.get("verdict") == "PASS_ALL_BUGS_CAUGHT" or rec.get("ok") is True
    assert [c["case_id"] for c in rec["cases"]] == [f"H{i:02d}" for i in range(1, 13)]
    for c in rec["cases"]:
        assert c["verdict"] == "PASS_BUG_CAUGHT"
        assert int(c.get("exit_code", c.get("returncode", 0))) != 0


def test_live_audit_report_clear_public_patched_and_synthetic_latches() -> None:
    la = json.loads((REPO_ROOT / "artifacts" / "live_audit_report.json").read_text(encoding="utf-8"))
    assert la["ok"] is True
    assert la["status"] == "CLEAR_PUBLIC_PATCHED_UPSTREAM"
    assert la["disclosure_classification"] == "CLEAR_PUBLIC_PATCHED_UPSTREAM"
    assert la["auto_embargo_latched"] is False
    assert la["unpatched_defect_count"] == 0
    assert la["ghsa_patched_verified"] is True
    assert la["upstream_pins_checked"] == EXPECTED_UPSTREAM_PIN_COUNT
    assert la["upstream_pin_mismatches"] == []
    assert la["surface_checks_passed"] == len(SURFACE_CHECKS)
    assert la["surface_checks_total"] == len(SURFACE_CHECKS)
    assert la["cve_reintro_verified"] is True

    # Synthetic negative 1: missing third_party checkout latches embargo fail-closed
    with tempfile.TemporaryDirectory() as td:
        fake = Path(td)
        (fake / "artifacts").mkdir()
        (fake / "artifacts" / "upstream_pin.json").write_text(
            (REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"),
            encoding="utf-8",
            newline="\n",
        )
        res = run_live_audit(fake)
        assert res["ok"] is False
        assert res["auto_embargo_latched"] is True
        assert res["status"] == "EMBARGO_AUTO_LATCHED"
        assert res["surface_checks_passed"] == 0

    # Synthetic negative 2: mutated security guard latches embargo fail-closed
    with tempfile.TemporaryDirectory() as td:
        fake = Path(td)
        (fake / "artifacts").mkdir()
        (fake / "artifacts" / "upstream_pin.json").write_text(
            json.dumps({"file_sha256": {}}), encoding="utf-8", newline="\n"
        )
        for chk in SURFACE_CHECKS:
            fp = fake / chk["file"]
            fp.parent.mkdir(parents=True, exist_ok=True)
            if chk["case_id"] == "H04":
                fp.write_text("fn from_digits() { /* guard removed */ }\n", encoding="utf-8", newline="\n")
            else:
                fp.write_text("\n".join(chk["required_tokens"]) + "\n", encoding="utf-8", newline="\n")
        res2 = run_live_audit(fake)
        assert res2["ok"] is False
        assert res2["auto_embargo_latched"] is True
        assert res2["unpatched_defect_count"] >= 1
        assert res2["ghsa_patched_verified"] is False


def test_verify_axioms_exact_per_module_and_report_table_lock() -> None:
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(REPO_ROOT / "lean"),
        capture_output=True,
        text=True,
        env=base_env(),
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms.lean failed: {proc.stderr}"

    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    guard_lines = [ln.strip() for ln in va_txt.splitlines() if ln.strip().startswith("/-- info:")]
    for gl in guard_lines:
        assert not any(b in gl for b in ("Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool")), gl

    counts: dict[str, list[int]] = {k: [0, 0] for k in EXPECTED_MODULE_AXIOMS}
    audited_names: set[str] = set()
    for gl in guard_lines:
        m = re.match(
            r"^/--\s+info:\s+'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s+-/$",
            gl,
        )
        assert m, f"Malformed #guard_msgs line: {gl}"
        name, status, ax_list = m.group(1), m.group(2), m.group(3)
        audited_names.add(name)
        bucket = classify_axiom_bucket(name)
        assert bucket in counts, f"Unclassified declaration: {name}"
        if status == "does not depend on any axioms":
            counts[bucket][0] += 1
        else:
            axioms = [a.strip() for a in (ax_list or "").split(",") if a.strip()]
            assert axioms == ["propext"], f"Forbidden axioms on {name}: {axioms}"
            counts[bucket][1] += 1

    assert len(audited_names) == EXPECTED_VERIFY_AXIOMS_TOTAL
    assert sum(v[0] for v in counts.values()) == EXPECTED_VERIFY_AXIOMS_ZERO
    assert sum(v[1] for v in counts.values()) == EXPECTED_VERIFY_AXIOMS_PROPEXT
    for mod, expected_pair in EXPECTED_MODULE_AXIOMS.items():
        assert tuple(counts[mod]) == expected_pair, f"Module {mod}: {counts[mod]} != {expected_pair}"

    # Verify per-module axiom split rows AND every backticked Lean theorem identifier in docs/REPORT.md
    report_md = (REPO_ROOT / "docs" / "REPORT.md").read_text(encoding="utf-8")
    expected_rows = [
        ("`HyperCodeCert.Proofs.SlotAH1FramingSmuggling`", "`15`", "`8` `[]`, `7` `[propext]`"),
        ("`HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim`", "`13`", "`12` `[]`, `1` `[propext]`"),
        ("`HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety`", "`6`", "`4` `[]`, `2` `[propext]`"),
        ("`HyperCodeCert.Proofs.Compositional`", "`5`", "`1` `[]`, `4` `[propext]`"),
        ("`HyperCodeCert.Spec.VectorSchema`", "`13`", "`12` `[]`, `1` `[propext]`"),
        ("`HyperCodeCert.BugInjection.Historical.*`", "`83`", "`77` `[]`, `6` `[propext]`"),
        ("`HyperCodeCert.BugInjection` (`All.lean`)", "`1`", "`0` `[]`, `1` `[propext]`"),
    ]
    for mod_cell, total_cell, split_cell in expected_rows:
        assert mod_cell in report_md, f"docs/REPORT.md missing module row {mod_cell}"
        assert total_cell in report_md, f"docs/REPORT.md missing total {total_cell}"
        assert split_cell in report_md, f"docs/REPORT.md missing split {split_cell}"

    # Every fully-qualified Lean theorem name cited in docs/REPORT.md must exist in VerifyAxioms.lean
    cited_thms = set(REPORT_LEAN_THM_RE.findall(report_md))
    missing_thms = sorted(t for t in cited_thms if t not in audited_names)
    assert missing_thms == [], f"Stale/unverified theorem identifiers in docs/REPORT.md: {missing_thms}"


def test_challenge_comparator_and_lowercase_neg_controls() -> None:
    ch_text = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    examples = re.findall(r"(?m)^example\b", ch_text)
    pins = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)", ch_text)
    assert len(examples) == EXPECTED_CHALLENGE_EXAMPLES
    assert len(pins) == EXPECTED_CHALLENGE_PINS
    assert len(re.findall(r"does not depend on any axioms -/", ch_text)) == EXPECTED_CHALLENGE_ZERO
    assert len(re.findall(r"depends on axioms: \[propext\] -/", ch_text)) == EXPECTED_CHALLENGE_PROPEXT
    guard_txt = "\n".join(ln for ln in ch_text.splitlines() if ln.strip().startswith("/-- info:"))
    assert not any(b in guard_txt for b in ("Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool"))

    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((REPO_ROOT / "comparator" / "hyper.json").read_text(encoding="utf-8"))
    assert comp_root == comp_sub
    assert comp_root["solution_module"] == "HyperCodeCert"
    assert comp_root["theorem_names"] == pins
    assert comp_root["permitted_axioms"] == ["propext"]
    assert "files" not in comp_root
    assert comp_root["lake_dir"] == "lean"
    assert comp_root["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert comp_root["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert comp_root["paranoid_kernel_receipt"]["lean_check_level"] == "KERNEL_PARANOID"
    assert len(comp_root["paranoid_kernel_receipt"]["kernels_passed"]) == 5

    # NTFS case-sensitive check for lowercase neg_*.lean files
    neg_dir = REPO_ROOT / "lean" / "neg"
    all_neg = sorted(neg_dir.glob("*.lean"))
    assert [p.name for p in all_neg if p.name.startswith("Neg")] == []
    lower_neg = [p.name for p in all_neg if p.name.startswith("neg_")]
    assert len(lower_neg) == 12


def test_dual_tcb_boundary_self_test_and_doc_lock() -> None:
    live = scan_trust_boundary(REPO_ROOT, tier1_cap_pct=5.0)
    assert live["ok"] is True
    assert live["anti_goodhart_vendor_excluded"] is True
    assert live["security_scans"]["lean_holes_found"] == {}
    assert live["security_scans"]["rust_unsafe_found"] == {}
    assert live["security_scans"]["rust_missing_forbid_unsafe"] == []
    assert live["security_scans"]["python_forbidden_calls_found"] == {}

    four = live["four_strata_project_owned"]
    five = live["five_strata_repo_sum"]
    assert four["partition_sum_exact"] is True
    assert four["tier1_pct_project_owned"] <= 5.0
    assert four["project_owned_total_loc"] + five["stratum5_vendored_canon_loc"] == five["five_strata_total_loc"]

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_checks"] == 13
    assert st["total_checks"] == 13
    assert st["checks"]["anti_goodhart_vendor_excluded"] is True
    assert st["checks"]["reject_unsafe_after_slash_star_string_literal"] is True
    assert st["checks"]["reject_rust_unsafe_after_quote_char_literal"] is True
    assert st["checks"]["reject_commented_out_forbid_unsafe"] is True
    assert st["checks"]["reject_rust_string_spoofed_forbid_unsafe"] is True
    assert st["checks"]["reject_lean_hole_after_primed_ident"] is True
    assert st["checks"]["reject_python_eval_after_string_literal"] is True
    assert st["checks"]["reject_silent_pass_mirage_rc0"] is True
    assert st["checks"]["reject_compile_error_spoofing_witness"] is True

    saved = json.loads((REPO_ROOT / "artifacts" / "trust_boundary_report.json").read_text(encoding="utf-8"))
    assert saved["ok"] is True
    assert saved["four_strata_project_owned"] == four
    assert saved["five_strata_repo_sum"] == five
    assert saved["self_test"]["ok"] is True

    t1_loc = str(four["stratum1_tier1_security_spec_loc"])
    proj_loc = f"{four['project_owned_total_loc']:,}"
    t1_pct = f"{four['tier1_pct_project_owned']:.4f}%"
    vendor_loc = f"{five['stratum5_vendored_canon_loc']:,}"
    full_loc = f"{five['five_strata_total_loc']:,}"
    full_pct = f"{five['tier1_pct_five_strata']:.4f}%"

    for doc_rel in ("README.md", "docs/TRUSTED_BASE.md", "docs/REPORT.md"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert t1_loc in txt, f"{doc_rel} missing Tier-1 LOC {t1_loc}"
        assert proj_loc in txt, f"{doc_rel} missing project-owned LOC {proj_loc}"
        assert t1_pct in txt, f"{doc_rel} missing project-owned Tier-1 % {t1_pct}"
        assert vendor_loc in txt, f"{doc_rel} missing vendored canon LOC {vendor_loc}"
        assert full_loc in txt, f"{doc_rel} missing 5-strata full LOC {full_loc}"
        assert full_pct in txt, f"{doc_rel} missing 5-strata Tier-1 % {full_pct}"


def test_hf_export_and_harbor_seeds_zero_overlap() -> None:
    hf = json.loads((REPO_ROOT / "artifacts" / "hf_bug_injection_export.json").read_text(encoding="utf-8"))
    seeds = json.loads((REPO_ROOT / "artifacts" / "codecert_bench_seeds.json").read_text(encoding="utf-8"))
    assert hf["row_count"] == 12
    assert len(hf["rows"]) == 12
    assert hf["language"] == "rust"
    assert seeds["seed_count"] == 4
    assert len(seeds["seeds"]) == 4
    assert seeds["core_cve_overlap_count"] == 0
    assert seeds["core_file_overlap_count"] == 0

    hf_cves = {r["advisory_id"] for r in hf["rows"]}
    hf_ghsas = {r["ghsa_id"] for r in hf["rows"] if r["ghsa_id"]}
    hf_files = {f for r in hf["rows"] for f in r["target_files"]}
    seed_cves = {s["advisory_id"] for s in seeds["seeds"]}
    seed_ghsas = {s["ghsa_id"] for s in seeds["seeds"] if s["ghsa_id"]}
    seed_files = {f for s in seeds["seeds"] for f in s["target_files"]}
    assert hf_cves.isdisjoint(seed_cves)
    assert hf_ghsas.isdisjoint(seed_ghsas)
    assert hf_files.isdisjoint(seed_files)

    key_sets = {tuple(sorted(r.keys())) for r in hf["rows"]}
    assert len(key_sets) == 1

    for row in hf["rows"]:
        assert row["bug_id"] == row["case_id"]
        assert row["license"] == "MIT"
        assert row["embargo_status"] == "clear_public_patched_upstream"
        if row["ghsa_id"] is not None:
            assert GHSA_RE.match(row["ghsa_id"])
        pp = REPO_ROOT / row["patch"]
        assert pp.is_file()
        raw_lf = pp.read_bytes().replace(b"\r\n", b"\n")
        assert hashlib.sha256(raw_lf).hexdigest() == row["patch_sha256"]
        assert raw_lf.decode("utf-8") == row["patch_diff"]

    sym_count = 0
    for seed in seeds["seeds"]:
        assert seed["ghsa_id"] is None
        cname, rel = seed["target_files"][0].split("/", 1)
        fp = REPO_ROOT / "third_party" / cname / rel
        if fp.is_file():
            txt = fp.read_text(encoding="utf-8", errors="replace")
            for sym in seed["target_symbols"]:
                assert sym in txt, f"Seed {seed['seed_id']} symbol {sym} missing at pinned HEAD"
                sym_count += 1
    if (REPO_ROOT / "third_party" / "hyper").is_dir():
        assert sym_count == 13


def test_lf_bom_zero_host_path_allowlist_and_dynamic_embargo_hygiene() -> None:
    bom: list[str] = []
    crlf: list[str] = []
    leaks: list[str] = []
    forbidden: list[str] = []
    bad_slugs: list[str] = []

    ledger_path = REPO_ROOT.parent / "Research" / "decision_workbench" / "constellation_freeze_ledger.json"
    forbidden_slugs: set[str] = set()
    if ledger_path.is_file():
        ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
        for entry in ledger.get("repos", []):
            name = str(entry.get("name", "")).strip().lower()
            status = str(entry.get("status", "")).strip()
            if name and name != "hyper-codecert" and status in {"T2_EMBARGOED_COORDINATED_DISCLOSURE", "FREEZE_IMMUTABLE", "T2_ACTIVE_IN_FLIGHT"}:
                forbidden_slugs.add(name)

    embargo_hits: list[str] = []
    for root, dirs, filenames in os.walk(REPO_ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() not in TEXT_EXTS and fn not in {".gitignore", ".gitattributes", "lean-toolchain"}:
                continue
            rel = p.relative_to(REPO_ROOT).as_posix()
            raw = p.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                bom.append(rel)
            if b"\r\n" in raw:
                crlf.append(rel)
            txt = raw.decode("utf-8", errors="replace")
            if HOST_LEAK_RE.search(txt):
                leaks.append(rel)
            if any(lbl in txt for lbl in FORBIDDEN_LABELS):
                forbidden.append(rel)
            if not rel.startswith("lean/Vendor/"):
                for slug in CODECERT_SLUG_RE.findall(txt.lower()):
                    if slug not in ALLOWED_PUBLIC_CODECERT_SLUGS:
                        bad_slugs.append(f"{rel}:{slug}")
                if forbidden_slugs:
                    low = txt.lower()
                    for slug in sorted(forbidden_slugs):
                        if slug in low:
                            embargo_hits.append(f"{rel}:{slug}")

    assert bom == [], f"UTF-8 BOM detected: {bom}"
    assert crlf == [], f"CRLF line endings detected: {crlf}"
    assert leaks == [], f"Host-path/username leak detected: {leaks}"
    assert forbidden == [], f"Forbidden label detected: {forbidden}"
    assert bad_slugs == [], f"Unlisted *-codecert slug detected: {bad_slugs}"
    assert embargo_hits == [], f"Non-shipped/embargoed repo mention detected: {embargo_hits}"


def test_metadata_docs_ux_and_total_vectors_lock() -> None:
    required_files = [
        "LICENSE",
        "LICENSE-DATA-CC0",
        "LICENSE-DOCS-CC-BY-4.0",
        "SECURITY.md",
        "CITATION.cff",
        "codemeta.json",
        ".zenodo.json",
        "formalization.yaml",
        "comparator.json",
        "comparator/hyper.json",
        "docs/TRUSTED_BASE.md",
        "docs/REPORT.md",
        "assets/hero-light.svg",
        "assets/hero-dark.svg",
        "README.md",
        "llms.txt",
        "AGENTS.md",
        ".github/workflows/ci.yml",
    ]
    for rel in required_files:
        assert (REPO_ROOT / rel).is_file(), f"Missing required archival/UX file: {rel}"

    readme_bytes = (REPO_ROOT / "README.md").read_bytes()
    llms_bytes = (REPO_ROOT / "llms.txt").read_bytes()
    agents_bytes = (REPO_ROOT / "AGENTS.md").read_bytes()
    assert len(readme_bytes) <= 8192, f"README.md exceeds 8192 B: {len(readme_bytes)}"
    assert len(llms_bytes) <= 2560, f"llms.txt exceeds 2560 B: {len(llms_bytes)}"
    assert len(agents_bytes) <= 2048, f"AGENTS.md exceeds 2048 B: {len(agents_bytes)}"

    readme_txt = readme_bytes.decode("utf-8")
    assert "assets/hero-dark.svg" in readme_txt
    assert "assets/hero-light.svg" in readme_txt
    assert "<!-- fleet:constellation:start -->" in readme_txt
    assert "<!-- fleet:constellation:end -->" in readme_txt
    badge_count = len(re.findall(r"https://img\.shields\.io/badge/", readme_txt))
    assert 1 <= badge_count <= 6, f"README badge count {badge_count} outside 1..6"

    sec_txt = (REPO_ROOT / "SECURITY.md").read_text(encoding="utf-8")
    assert "https://github.com/hyperium/hyper/security/advisories/new" in sec_txt
    assert "https://github.com/hyperium/hyper" in sec_txt
    assert "third_party/" not in sec_txt

    cm = json.loads((REPO_ROOT / "codemeta.json").read_text(encoding="utf-8"))
    zn = json.loads((REPO_ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    cff = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    fyaml = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    var = json.loads((REPO_ROOT / "artifacts" / "verify_all_report.json").read_text(encoding="utf-8"))

    assert "elapsed_sec" not in json.dumps(var)
    assert var["ok"] is True
    assert cm["version"] == zn["version"] == "1.0.0"
    assert cm["datePublished"] == cm["dateModified"] == zn["publication_date"]
    assert f'version: "{cm["version"]}"' in cff
    assert f'date-released: "{cm["datePublished"]}"' in cff
    assert zn["license"] == "MIT"
    assert zn["creators"][0]["orcid"] == "0009-0007-1081-324X"
    assert "affiliation" not in zn["creators"][0]
    assert 'version: "v0.4"' in fyaml
    assert 'verification_command: "python scripts/verify_all.py --strict"' in fyaml

    for doc_rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert str(EXPECTED_TOTAL_VECTORS) in txt, f"{doc_rel} missing total_vectors={EXPECTED_TOTAL_VECTORS}"
