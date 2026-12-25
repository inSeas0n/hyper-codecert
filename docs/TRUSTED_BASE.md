# Trusted Computing Base & Human-Audit Boundary (`docs/TRUSTED_BASE.md`)

`HyperCodeCert` partitions human-audited security specifications, line-anchored executable models,
machine-checked Pure-`Init` Lean `4.37.0` proofs, safe `#![forbid(unsafe_code)]` Rust + Python
host verification harnesses, and vendored shared proof libraries under a strict **post-freeze
Anti-Goodhart Dual-TCB accounting contract** computed directly from
[`artifacts/trust_boundary_report.json`](../artifacts/trust_boundary_report.json) after freezing
all `.lean`, `.rs`, and `.py` source files.

## 1. Anti-Goodhart Dual-TCB Partition (`62` Frozen Code Files)

To prevent TCB denominator inflation ("Goodharting") via vendored shared libraries,
[`scripts/trust_audit.py`](../scripts/trust_audit.py) enforces **`anti_goodhart_vendor_excluded = true`**:
the verbatim vendored `ConstellationCore v1.5.0` canon (`4,109` stripped code LOC) is **strictly
excluded** from both the numerator and denominator of the project-owned Tier-1 audit budget
(`<= 5.00%`, campaign target `< 1.40%`). Both the strict 4-strata project-owned partition and the
5-strata full-repository sum are reported transparently below.

### 1.1 Strict 4-Strata Project-Owned Partition (`7,171` LOC across `61` Project Files)

| Stratum | Scope & Files | Code LOC | Share of Project LOC | Human Audit Role |
| :--- | :--- | :---: | :---: | :--- |
| **Stratum 1 — Tier-1 Security Spec** | [`lean/HyperCodeCert/Spec/SecuritySpec.lean`](../lean/HyperCodeCert/Spec/SecuritySpec.lean) (`1` file, `0` imports, `19` Tier-1 predicates/invariants covering `H01`–`H12`) | **93** | **1.2969%** (`<= 5.00%`) | Direct line-by-line human review (`2.6972%` of `3,448` project Lean LOC; transitive import closure = `93` LOC; `0` forbidden holes) |
| **Stratum 2 — Tier-2 Executable Models** | `lean/HyperCodeCert/Spec/{SlotAH1FramingSmuggling,SlotBH2FrameFloodReclaim,SlotCHttpHeaderMapSafety,VectorSchema}.lean` (`4` files) | **909** | **12.6761%** | Line-anchored semantic correspondence vs. pinned `hyper v1.13.1`, `h2 v0.4.21`, `http v1.6.0` + `156/156` live safe-Rust parity |
| **Stratum 3 — Disjoint Lean Proofs** | `Proofs/*.lean` (`4` files, `1,287` LOC), `BugInjection/{All,Historical/H01..H12/*}.lean` (`37` files, `666` LOC), `{HyperCodeCert,Challenge,VerifyAxioms,EmitGoldenVectors}.lean` (`4` files, `493` LOC) (`45` files) | **2,446** | **34.1096%** | Machine-checked by **5/5** independent Lean `4.37.0` kernels (`136` project public theorems: `114 []`, `22 [propext]`; `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`) |
| **Stratum 4 — Safe Host Code** | `4` `#![forbid(unsafe_code)]` Rust files (`1,207` LOC) + `7` Python runner/audit/verifier/test files (`2,516` LOC) (`11` files) | **3,723** | **51.9174%** | Live safe-Rust parity (`156/156`, `0` `unsafe`, `12/12` direct public crate APIs), isolated `TemporaryDirectory()` CVE-reintro (`12/12`), deterministic replay & `13/13` hard-negative self-tests |
| **Project-Owned Disjoint Sum** | **`93 + 909 + 2,446 + 3,723 = 7,171` LOC (`61` project files)** | **7,171** | **100.0000%** | **Combined Tier-1 + Tier-2 manual audit surface: `1,002 / 7,171 = 13.9729%`** (`partition_sum_exact = true`) |

### 1.2 Full 5-Strata Repository Total (`11,280` LOC across `62` Code Files)

| Stratum | Scope & Files | Code LOC | Share of Full Repo | Audit Role |
| :--- | :--- | :---: | :---: | :--- |
| **Strata 1–4 — Project-Owned Code** | All `61` project-owned `.lean`, `.rs`, and `.py` files | **7,171** | **63.5727%** | Tier-1 (`93`), Tier-2 (`909`), Disjoint Proofs (`2,446`), Safe Host (`3,723`) |
| **Stratum 5 — Vendored Canon (Excluded from Tier-1 Denominator)** | [`lean/Vendor/ConstellationCoreSingle.lean`](../lean/Vendor/ConstellationCoreSingle.lean) (`ConstellationCore v1.5.0`, verbatim unmodified, `225,993 B`, `5,019` raw lines, `254` public canon theorems + `51` private canon lemmas) | **4,109** | **36.4273%** | SHA-256 pinned in [`artifacts/constellation_core_pin.json`](../artifacts/constellation_core_pin.json) (`81612c0a...56fc`, commit `a48bb7a7...e7d2`); machine-checked under the same `5/5` Lean `4.37.0` kernels |
| **5-Strata Full-Repo Sum** | **`7,171 + 4,109 = 11,280` LOC (`62` frozen code files)** | **11,280** | **100.0000%** | **Full-repo Tier-1 ratio: `93 / 11,280 = 0.8245%`** (informational only; gate enforced on `1.2969%`) |

- **Security Scans (`artifacts/trust_boundary_report.json`):** `lean_holes_found = {}` (`0` occurrences of `sorry`, `sorryAx`, `admit`, `native_decide` across all `51` positive `.lean` modules), `rust_unsafe_found = {}` (`0` `unsafe` blocks/fns/traits/impls/attrs/`extern "..."`), `rust_missing_forbid_unsafe = []` (`4/4` harness `.rs` files enforce `#![forbid(unsafe_code)]`), and `python_forbidden_calls_found = {}` (`0` occurrences of `eval`, `exec`, `__import__`, `os.system`, `os.popen`, `pickle.loads` via zero-exemption stdlib `tokenize`).
- **Hard-Negative Self-Test (`13/13` Passed):** `anti_goodhart_vendor_excluded`, `reject_unsafe_after_slash_star_string_literal`, `reject_rust_unsafe_after_quote_char_literal`, `reject_commented_out_forbid_unsafe`, `reject_rust_string_spoofed_forbid_unsafe`, `reject_rust_unsafe_async_and_extern_c`, `reject_lean_sorry_after_quote_char_literal`, `reject_lean_hole_after_primed_ident`, `reject_lean_hole_after_string_literal`, `reject_python_eval_after_string_literal`, `reject_silent_pass_mirage_rc0`, `reject_compile_error_spoofing_witness`, and `reject_corrupt_patch_apply`.

### 1.3 Exact Reconciliation vs. `rc trust-audit boundary`

Both [`scripts/trust_audit.py`](../scripts/trust_audit.py) (`artifacts/trust_boundary_report.json`) and
`rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg --pretty`
([`artifacts/rc_trust_boundary_receipt.json`](../artifacts/rc_trust_boundary_receipt.json)) scan the
exact same **`62`** code files (`51` positive `.lean` + `4` Rust `.rs` + `7` Python `.py`),
reporting `0` `sorry`, `0` critical Lean holes, and `beta_audit = 0.0` (`PASS_BOUNDARY_WITHIN_BUDGET`):

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary` | Exact Delta & Explanation |
| :--- | :---: | :---: | :--- |
| **Files Scanned** | `62` | `62` | `0` (identical file set; `third_party/` and `lean/neg/` excluded) |
| **Lean Code LOC (`51` files)** | `7,557` (`93 + 909 + 2,446 + 4,109`) | `7,557` (`machine_verified_loc`) | **`0` LOC delta** (exact Lean comment-stripping parity) |
| **Safe Host LOC (`11` files)** | `3,723` (`1,207` Rust + `2,516` Python) | `3,671` (`safe_host_loc`) | **`+52` LOC** — `rc` strips Python triple-quoted docstrings (`"""..."""`), whereas `scripts/trust_audit.py` strips `#` comments only and audits all non-comment/non-string Python tokens via `tokenize` |
| **Full-Repo Code LOC** | `11,280` | `11,228` (`total_loc`) | **`+52` LOC** (100% attributable to Python docstrings above) |

## 2. Line-Anchored Tier-2 Model & Safe Host Breakdown

### 2.1 Tier-2 Executable Models (`909` LOC across `4` Files)

| Tier-2 Model File | Code LOC | Pinned Upstream Source Anchors | Covered Advisories |
| :--- | :---: | :--- | :--- |
| [`lean/HyperCodeCert/Spec/SlotAH1FramingSmuggling.lean`](../lean/HyperCodeCert/Spec/SlotAH1FramingSmuggling.lean) | **127** | `hyper/src/proto/h1/{role,decode}.rs`, `hyper/src/headers.rs`, `hyper/src/body/length.rs`, `http/src/header/value.rs` | `H01`–`H06` |
| [`lean/HyperCodeCert/Spec/SlotBH2FrameFloodReclaim.lean`](../lean/HyperCodeCert/Spec/SlotBH2FrameFloodReclaim.lean) | **233** | `h2/src/proto/mod.rs`, `h2/src/proto/streams/{counts,recv,streams}.rs`, `h2/src/codec/framed_read.rs`, `h2/src/frame/head.rs` | `H07`–`H10` |
| [`lean/HyperCodeCert/Spec/SlotCHttpHeaderMapSafety.lean`](../lean/HyperCodeCert/Spec/SlotCHttpHeaderMapSafety.lean) | **132** | `http/src/header/map.rs` | `H11`–`H12` |
| [`lean/HyperCodeCert/Spec/VectorSchema.lean`](../lean/HyperCodeCert/Spec/VectorSchema.lean) | **417** | `156` golden vectors (`13 × 12`) + `ConstellationCore.WireJson` JSON emitter | `H01`–`H12` |
| **Tier-2 Subtotal** | **909** | **22 SHA-256-Locked Upstream Files (`artifacts/upstream_pin.json`)** | **`156 / 156` Parity (`r = 1.0`)** |

### 2.2 Safe Host Surface Breakdown (`3,723` LOC across `11` Files)

| File | Language | Code LOC | Verification Role |
| :--- | :---: | :---: | :--- |
| [`harness/build.rs`](../harness/build.rs) | Rust (`forbid(unsafe)`) | **16** | Pure-Rust rebuild nonce listener (`cargo:rerun-if-env-changed=HYPER_CODECERT_REBUILD_NONCE`; `0` source extraction) |
| [`harness/src/lib.rs`](../harness/src/lib.rs) | Rust (`forbid(unsafe)`) | **629** | Safe `TokioIo`, `UnknownLenBody`, live `hyper`/`h2` in-memory `tokio::io::duplex` drivers & static-counter `DropProbe` (`H12`) |
| [`harness/tests/golden_vectors_parity.rs`](../harness/tests/golden_vectors_parity.rs) | Rust (`forbid(unsafe)`) | **305** | Live `156/156` differential parity test driving unmodified `hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0` public APIs |
| [`harness/tests/bug_injection_witnesses.rs`](../harness/tests/bug_injection_witnesses.rs) | Rust (`forbid(unsafe)`) | **257** | `12/12` `WITNESS_*`-wrapped multi-clause live regression suite for isolated TempDir CVE-reintroduction |
| [`scripts/audit_live_hyper.py`](../scripts/audit_live_hyper.py) | Python | **240** | Read-only fail-closed live upstream pin (`22` files) + comment-stripped 12-guard surface auditor (`CLEAR_PUBLIC_PATCHED_UPSTREAM`) |
| [`scripts/build_comparator.py`](../scripts/build_comparator.py) | Python | **100** | Deterministic Palomar `comparator.json` & `comparator/hyper.json` builder |
| [`scripts/emit_exports.py`](../scripts/emit_exports.py) | Python | **482** | Emits `upstream_pin.json`, `cve_reintro_spec.json`, `hf_bug_injection_export.json` & `codecert_bench_seeds.json` |
| [`scripts/run_cve_reintro.py`](../scripts/run_cve_reintro.py) | Python | **226** | Isolated `TemporaryDirectory()` `12/12` CVE-reintroduction callback & standalone runner with per-case build nonces |
| [`scripts/trust_audit.py`](../scripts/trust_audit.py) | Python | **497** | Anti-Goodhart Dual-TCB scanner, literal-aware Lean/Rust/Python lexers & `13/13` hard-negative self-test |
| [`scripts/verify_all.py`](../scripts/verify_all.py) | Python | **467** | Deterministic single-entry `--strict` verifier (`artifacts/verify_all_report.json`, zero volatile timestamps) |
| [`tests/test_hyper_codecert.py`](../tests/test_hyper_codecert.py) | Python | **504** | Fail-closed `pytest` suite locking pins, Lean axioms, parity, CVE-reintro, TCB, allowlist & embargo hygiene |

## 3. Explicit Rust Harness Instrumentation Boundary (`12 / 12` `direct_public_crate_api`)

Every Rust file in `harness/` compiles under `#![forbid(unsafe_code)]` against unmodified upstream
`hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0` (redirected cleanly via `[patch.crates-io]` in
`harness/Cargo.toml`) with **zero C/C++ dependencies**, **zero inline stubs**, and **zero `build.rs`
source extraction** (`12/12` `direct_public_crate_api`):

- **`H01`–`H04`, `H06` (`hyper v1.13.1`):** Driven live through `hyper::server::conn::http1::Builder`
  (`keep_alive(true)`, `half_close(true)`) and `hyper::client::conn::http1::handshake` over
  in-memory `tokio::io::duplex` streams.
- **`H05`, `H11`, `H12` (`http v1.6.0`):** Driven live through `http::HeaderValue::{from_str, from_bytes}`
  and `http::HeaderMap::{try_with_capacity, try_reserve, drain}` (with a zero-heap static
  `AtomicUsize` `DropProbe` observing linear ownership even under reverted double-drop).
- **`H07`–`H10` (`h2 v0.4.21`):** Driven live through `h2::server::Builder::handshake` over
  in-memory `tokio::io::duplex` streams emitting RFC 9113 binary frames (`SETTINGS`, `HEADERS`,
  `DATA`, `CONTINUATION`, `RST_STREAM`) and inspecting server `GOAWAY(ENHANCE_YOUR_CALM = 11)`.

## 4. Modeling Boundaries & Explicit Assumptions

1. **Lean `4.37.0` Kernel & Palomar Replay:** All `136` project public theorems (`114 []`,
   `22 [propext]`) and `254` vendored canon theorems compile in Pure-`Init` Lean `4.37.0` (`0`
   Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`), and all `57`
   headline pins in `lean/Challenge.lean` replay across `5/5` independent kernels (`con-leche`,
   `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
2. **Compiler & Runtime TCB:** We trust `rustc`, Cargo lockfile resolution, `tokio`, `bytes`,
   `httparse`, and OS networking primitives.
3. **Model-to-Rust Correspondence Boundary:** Executable differential parity (`156/156`, `r = 1.0`,
   `max_abs_drift = 0.0`) and `12/12` isolated `TemporaryDirectory()` CVE-reintroduction kills
   (`W3 r = 1.0`) empirically ground the Tier-2 Lean models against compiled `hyper`/`h2`/`http`,
   rather than constituting an automated MIR-to-Lean syntactic refinement proof.
4. **Scoped Invariants & Explicit Exclusions:** Each proof models the exact patched guard invariant
   for `H01`–`H12` (including operational `TransSys` reachability for `H01`, `H07`–`H10`, and
   `H12`). Timing side channels, TLS stacks, HTTP/3 (QUIC), and external reverse-proxy setups are
   outside scope.
