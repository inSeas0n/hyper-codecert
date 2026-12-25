# Independent Blind Deep Review — `hyper-codecert` (`v1.0.0`)

**Targets Reviewed:** `hyperium/hyper v1.13.1` (`16ac4b5f42b0`), `hyperium/h2 v0.4.21` (`d1a9b403a6fc`), `hyperium/http v1.6.0` (`91b02a18413b`)  
**Initial Blind Verdict:** **`PASS_WITH_MINOR_NOTES`** (`0 CRITICAL`, `0 MAJOR`, `5 MINOR`, `2 NIT`)  
**Post-Remediation Status:** **`PASS` (All `5/5` Minor findings and Nit #2 remediated & machine re-verified)**

---

## Verified Strengths

1. **Exhaustive Pure-`Init` Lean 4.37.0 Proof & Axiom Discipline**
   - `lean/VerifyAxioms.lean` pins all **136/136** public theorems in `lean/HyperCodeCert/` (`0` missing, `0` extra): **114** zero-axiom `[]` and **22** `[propext]`, with **0** `sorry`, `admit`, `native_decide`, `Classical.choice`, or `Quot.sound`.
   - `lean/Challenge.lean` contains **44** anonymous `example` restatements and **57** `#guard_msgs` axiom pins (`41 []`, `16 [propext]`), matching `comparator.json`, `comparator/hyper.json`, and `formalization.yaml` `main_results` 1:1. All **54/54** `file_sha256` digests in `comparator.json` match disk verbatim.
   - `lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, `225,993 B`, `5,019` lines, `254` public + `51` private canon theorems) matches `artifacts/constellation_core_pin.json` (`81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`) and is strictly excluded from the project-owned Tier-1 TCB denominator (`93 / 7,171 = 1.2969% <= 5.00%`; `11,280` 5-strata full-repo LOC, `0.8245%`).
   - `lean/neg/neg_01_h01_te_cl_smuggle.lean`..`neg_12_h12_drain_double_drop.lean`: all **12/12** are genuine semantic refutations (`by decide` against clean Tier-2 gates; valid imports/types, zero syntax errors).

2. **Non-Question-Begging, Symmetric `Protocol.TransSys` Transition Systems (`H01`, `H07`–`H10`, `H12`)**
   - All 6 operational systems (`H1ConnStep`, `H2EmptyDataStep`, `H2ContinuationStep`, `H2ResetBudgetStep`, `H2StreamReclaimStep`, `HeaderMapDrainStep`) parameterize a single shared inductive relation by the policy/gate (or `zeroEntriesUpfront : Bool` for `H12`) and use identical violation observers (`dualHeaderExposed`/`reusedAfterDual`, `floodBreached`, `budgetBreached`, `reclaimBreached`, `doubleDropped`) across clean and reverted systems.
   - Clean invariants hold via `inv_holds_all_reachable`, while every reverted system in `lean/HyperCodeCert/BugInjection/Historical/H{01,07,08,09,10,12}/Witness.lean` constructs an explicit `Reachable` counterexample trace (including `H12`'s 4-step `beginDrain -> drainNext -> forgetDrain -> dropMap` double-drop trace).

3. **Line-Anchored Fidelity to Live Pinned Upstream Rust Sources**
   - Pinned git checkouts in `third_party/{hyper,h2,http}` match exact target commits (`16ac4b5f42b0933d95ae9782c635d5d4c7173afc`, `d1a9b403a6fc180c47e720274ad8f819d5187716`, `91b02a18413b9fe27eab7c1978953abb6445be7d`) with **22/22** LF-canonical SHA-256 matches in `artifacts/upstream_pin.json`.

4. **Safe Live Rust Harness (`#![forbid(unsafe_code)]`) & Non-Masked Multi-Hunk Witnesses**
   - All 4 Rust files (`harness/build.rs`, `harness/src/lib.rs`, `harness/tests/golden_vectors_parity.rs`, `harness/tests/bug_injection_witnesses.rs`) enforce `#![forbid(unsafe_code)]` with **0** `unsafe` usage, **0** inline stubs, and `[patch.crates-io]` directly binding `third_party/{hyper,h2,http}`.
   - Multi-hunk patches (`patches/H01.diff` 3 hunks, `patches/H05.diff` 2 hunks, `patches/H11.diff` 2 hunks) use non-short-circuiting `violations: Vec<String>` accumulators in `harness/tests/bug_injection_witnesses.rs`.
   - `artifacts/golden_vectors.json` (**156** vectors: **95** accept / **61** reject; SHA-256 `51595d50b695a89779b7a6dd7a84e7234ded52f7fa0248ce34863e8ac84b95c9`) matches live Rust parity (`156/156`, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).

5. **Metadata Consistency, Disjoint Exports, Attribution & Hygiene**
   - All numerical metrics match uniformly across `README.md`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `SECURITY.md`, `formalization.yaml`, `comparator.json`, `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `llms.txt`, `assets/hero-{light,dark}.svg`, and `artifacts/*.json`.
   - 4-way patch SHA-256 parity holds across `patches/H01..H12.diff`, `artifacts/cve_reintro_spec.json`, and `artifacts/hf_bug_injection_export.json`.
   - `artifacts/codecert_bench_seeds.json` (`S1`–`S4`) has **0** advisory/file overlap with `H01`–`H12`, and **13/13** `target_symbols` exist verbatim in `third_party/`.
   - Attribution (`Jordan D. Endres`, ORCID `0009-0007-1081-324X`, `Gemini 4 Neon (XHigh)`, non-affiliation disclaimer) is uniform; **0** host path leaks, **0** embargoed repo mentions, **0** BOMs, and **0** CRLF.

---

## Findings & Post-Review Resolution Log

### CRITICAL / MAJOR
*None.*

### MINOR (All 5 Resolved)

1. **`HeaderMapReserveSafe` (`H11`) bidirectional liveness clause (`lean/HyperCodeCert/Spec/SecuritySpec.lean`) — RESOLVED**
   - Added explicit acceptance conjunct requiring `∃ rawCap, fn curLen additional wordBound = some rawCap` whenever `(curLen + additional) + (curLen + additional) / 3 ≤ wordBound` and `≤ HEADERMAP_MAX_SIZE`, eliminating trivial `fun _ _ _ => none` models. Proved constructively via `nextPow2HeaderMap_some_of_le` in `lean/HyperCodeCert/Proofs/SlotCHttpHeaderMapSafety.lean` (zero `Classical.choice`, zero `Quot.sound`).
2. **Parity output echo on `h04_cl_digits` and `h08_h2_continuation` (`harness/src/lib.rs`, `harness/tests/golden_vectors_parity.rs`) — RESOLVED**
   - Added `req0_body_exact_len: Option<u64>` sourced directly from live `hyper` `req.body().size_hint().exact()` for `h04_cl_digits` (eliminating `v.expected_out` echo across all accept rows up to `u64::MAX - 2`), and added explicit `assert_eq!(reason, 11, ...)` (`GOAWAY(ENHANCE_YOUR_CALM)`) verification on every `h08_h2_continuation` reject row. Re-verified `156/156` exact parity (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
3. **`H06` (`GHSA-f67m-9j94-qv9j`) safe-Rust UB-free patch scoping (`docs/REPORT.md` §5) — RESOLVED**
   - Added explicit limitation note (4) in `docs/REPORT.md` §5 documenting that `SecuritySpec.lean` models all three `MaybeUninit<HeaderIndices>` bounds and `scripts/audit_live_hyper.py` verifies `MaybeUninit<HeaderIndices>` / `parse_request_with_uninit_headers`, while `patches/H06.diff` and `BugInjection/Historical/H06` revert strictly the `< 65536` header-name length bound to remain UB-free under `#![forbid(unsafe_code)]`.
4. **Denominator label in `H01` witness message (`harness/tests/bug_injection_witnesses.rs`) — RESOLVED**
   - Updated `test_witness_h01_te_cl_get_smuggling` panic label from `({}/2 clauses violated)` to `({}/3 clauses violated)` to match all 3 hunks in `patches/H01.diff`.
5. **Unconstrained `(hasTe = false, hasCl = true)` clause in `H1ClientGetUnknownBodySafe` (`lean/HyperCodeCert/Spec/SecuritySpec.lean`, `lean/HyperCodeCert/Proofs/SlotAH1FramingSmuggling.lean`) — RESOLVED**
   - Added the 4th conjunct `(hasTe = false → hasCl = true → fn isBodyless false true = false)` and proved it constructively in `h1ClientEmitChunked_safe` (zero axioms).

### NIT (Addressed / Noted)

1. **`HeaderMap::try_reserve` existing-capacity floor (`lean/HyperCodeCert/Spec/SlotCHttpHeaderMapSafety.lean`) — NOTED**
   - Documented model boundary: Tier-2 models target power-of-two capacity from `curLen + additional` directly; all `vectorsH11` rows with `curLen > 0` exceed initial allocation capacity and match live `http v1.6.0` identically.
2. **Redundant `classify_reintro_result` branch (`scripts/trust_audit.py`) — RESOLVED**
   - Consolidated duplicate return branch in `classify_reintro_result`; all `13/13` hard-negative self-tests pass.
