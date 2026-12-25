# HyperCodeCert: Pure-Init Lean 4.37.0 & Safe Rust Real-Code Formal Verification Suite for `hyperium/hyper` (`v1.13.1`), `h2` (`v0.4.21`), and `http` (`v1.6.0`)

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**Date:** `2026-12-25` · **Version:** `1.0.0` · **Targets:** `hyperium/hyper v1.13.1` (`16ac4b5f42b0`, `MIT`), `hyperium/h2 v0.4.21` (`d1a9b403a6fc`, `MIT`), `hyperium/http v1.6.0` (`91b02a18413b`, `MIT OR Apache-2.0`)  
**Audit Status:** **`PASS_EXACT_PARITY` / `PASS_ALL_BUGS_CAUGHT` / `CLEAR_PUBLIC_PATCHED_UPSTREAM`** (`auto_embargo_latched = false`; `156/156` live safe-Rust parity, `12/12` isolated TempDir CVE-reintroduction kills; see [`SECURITY.md`](../SECURITY.md))

---

## Abstract

We present **HyperCodeCert**, a Pure-`Init` Lean `4.37.0` [1] real-code formal verification,
`BugInjection/` non-vacuity disproof, and `#![forbid(unsafe_code)]` Rust differential verification
campaign targeting the production Hyperium HTTP stack pinned read-only at official release tags:
**`hyperium/hyper v1.13.1`** (`16ac4b5f42b0933d95ae9782c635d5d4c7173afc`, `MIT`),
**`hyperium/h2 v0.4.21`** (`d1a9b403a6fc180c47e720274ad8f819d5187716`, `MIT`), and
**`hyperium/http v1.6.0`** (`91b02a18413b9fe27eab7c1978953abb6445be7d`, `MIT OR Apache-2.0`),
with `22` LF-canonical SHA-256-locked source files in `artifacts/upstream_pin.json`. Spanning three
strictly disjoint protocol slots—HTTP/1.1 Framing, Smuggling & Parser Initialization (`H01`–`H06`),
HTTP/2 Binary Framing, Flood Ceilings & Stream Reclamation (`H07`–`H10`), and `http::HeaderMap`
Capacity & Linear Drain Ownership (`H11`–`H12`)—the campaign formalizes twelve published and
upstream-patched historical CVEs/GHSAs atop verbatim vendored **`ConstellationCore v1.5.0`** across
six pillars (`ByteSec`, `Protocol`, `MemLayout`, `WireJson`, `CertComb`, `PairwiseWitness`; `36`
canon references).

Across `51` positive Pure-`Init` Lean `4.37.0` modules under `lean/` (`50` project-owned + `1`
verbatim vendored `ConstellationCoreSingle.lean`, `119/119` Lake jobs, `0` Mathlib, `0 sorry`,
`0 native_decide`), `lean/VerifyAxioms.lean` audits **136** project-owned public theorems (**114**
zero-axiom `[]`, **22** `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`) alongside **254**
vendored canon theorems (**390** public theorems total). In `lean/Challenge.lean`, **44** anonymous
`example` mirrors and **57** `#guard_msgs` axiom pins (`41 []`, `16 [propext]`) replay cleanly across
**5/5** independent Lean `4.37.0` kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`,
`leanchecker-paranoid`, `nanoda_bin`), while **12/12** lowercase negative controls
(`lean/neg/neg_01_h01_te_cl_smuggle.lean`..`neg_12_h12_drain_double_drop.lean`) are refuted by the
kernel (`rc = 1`). Driving unmodified `hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0` directly via
their public Rust APIs under `#![forbid(unsafe_code)]` (`0` inline stubs, `0` `build.rs` source
extractions) achieves **156/156** exact differential parity (`agreement_rate = 1.0`,
`pearson_r = 1.0`, `max_abs_drift = 0.0`, `95` accept / `61` reject, `0` `unsafe`), **12/12
`PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` CVE-reintroduction runs
(`live_repo_unchanged = true`, `W3 r = 1.0`), and an Anti-Goodhart Dual-TCB Tier-1 specification
boundary of **1.2969%** (`93 / 7,171` project-owned code LOC `<= 5.00%`, strictly excluding `4,109`
LOC of vendored canon; `11,280` full-repo LOC, informational full-repo ratio `0.8245%`).

---

## 1. Motivation & Protocol Scope

The Hyperium trio (`hyper`, `h2`, `http`) forms the foundational HTTP/1.1 and HTTP/2 transport
layer across the Rust ecosystem, implementing HTTP semantics [2], HTTP/1.1 message syntax and
framing [3], HTTP/2 binary framing and stream lifecycle [4], and HPACK header compression [5].
Historical vulnerabilities across these three crates demonstrate four high-impact failure modes in
production Rust HTTP stacks: (1) HTTP/1.1 request smuggling via conflicting `Transfer-Encoding` and
`Content-Length` precedence, non-final `chunked` encodings, wrapping `u64` chunk sizes, permissive
`+`-prefixed `Content-Length` parsing, and CR/LF header splitting; (2) parser slice/bounds hazards
around `MaybeUninit<HeaderIndices>` initialization; (3) HTTP/2 algorithmic complexity and memory
exhaustion via unbounded empty `DATA` frames, `CONTINUATION` header-block floods, local error-reset
loops, and pending-accept `RST_STREAM` accumulation; and (4) `unsafe` memory/capacity bugs in
`http::HeaderMap` (`try_reserve` next-power-of-two overflow and `HeaderMap::drain` linear ownership
double-drop on iterator leak).

**HyperCodeCert** binds constructive Pure-`Init` Lean `4.37.0` proofs [1] directly to live pinned
`hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0` without mutating upstream source:

1. **Two-Tier Pure-`Init` Lean `4.37.0` Proof Tower:** Separates a `93`-LOC human-auditable Tier-1
   specification (`SecuritySpec.lean`, `0` imports, `0` tautologies) from `909` LOC of line-anchored
   Tier-2 executable models and `2,446` LOC of disjoint soundness proofs and `BugInjection/`
   non-vacuity disproofs.
2. **Executable Differential Parity (`156` Golden Vectors):** Evaluates all twelve advisory models
   inside Lean `4.37.0` via `ConstellationCore.WireJson` into `artifacts/golden_vectors.json`
   (`13` vectors per advisory) and exercises unmodified `hyper`, `h2`, and `http` crates directly
   under `#![forbid(unsafe_code)]` Rust.
3. **Isolated `TemporaryDirectory()` CVE-Reintroduction (`12/12`):** Reverts each historical patch
   (`patches/H01.diff`..`patches/H12.diff`) one diff at a time inside disposable directories, cleans
   mutated workspace crates while preserving warm crates.io rlibs, and verifies every reversion fails
   non-zero (`rc = 101`) with its canonical `WITNESS_*` token while preserving
   `live_repo_unchanged = true`.

---

## 2. Complete `H01`–`H12` Coverage Matrix (`hyper v1.13.1` + `h2 v0.4.21` + `http v1.6.0`)

| ID | Advisory / CVE | Slot & Standard | Upstream Rust Target | Tier-1 Predicate & Canonical `WITNESS_*` Token (`12/12` Caught) |
| :---: | :--- | :--- | :--- | :--- |
| `H01` | `CVE-2020-35863` (`GHSA-h3qr-rq2j-74w4`) | Slot A · RFC 9112 [3] | `hyper/src/proto/h1/role.rs` (dual TE+CL strip/close & GET unknown body) | `H1ServerDualFramingSafe`, `H1ClientGetUnknownBodySafe`, `H1ConnDesyncInvariant` · `WITNESS_H01_TE_CL_GET_SMUGGLING` |
| `H02` | `CVE-2021-21299` (`GHSA-6hfq-h8hq-87mf`) | Slot A · RFC 9112 [3] | `hyper/src/proto/h1/role.rs` (multi-TE non-final `chunked` reject) | `H1MultiTeChunkedSafe` · `WITNESS_H02_MULTI_TE_NONFINAL_CHUNKED` |
| `H03` | `CVE-2021-32714` (`GHSA-5h46-h7hh-c6x9`) | Slot A · RFC 9112 [3] | `hyper/src/proto/h1/decode.rs` (checked `u64` chunk hex decode) | `ChunkHexStepSafe` · `WITNESS_H03_CHUNK_SIZE_U64_OVERFLOW` |
| `H04` | `CVE-2021-32715` (`GHSA-f3pg-qwvg-p99c`) | Slot A · RFC 9110 [2] | `hyper/src/headers.rs`, `body/length.rs` (`1*DIGIT` `Content-Length`) | `ContentLengthDigitsSafe` · `WITNESS_H04_CONTENT_LENGTH_PLUS_PREFIX` |
| `H05` | `CVE-2017-18587` (`GHSA-q89x-f52w-6hj2`) | Slot A · RFC 9110 [2] | `http/src/header/value.rs` (reject CR/LF/CTL header splitting) | `HeaderValueBytesSafe` · `WITNESS_H05_HEADER_CRLF_SPLITTING` |
| `H06` | `GHSA-f67m-9j94-qv9j` | Slot A · RFC 9112 [3] | `hyper/src/proto/h1/role.rs` (`MaybeUninit<HeaderIndices>` & `< 65536` name bound) | `H1HeaderIndicesInitSafe` · `WITNESS_H06_H1_PARSER_HEADER_BOUNDS_INIT` |
| `H07` | `GHSA-q83h-524g-xf6h` | Slot B · RFC 9113 [4] | `h2/src/proto/streams/counts.rs` (`MAX_RECV_EMPTY_DATA_FRAMES = 100`) | `H2EmptyDataGateSafe`, `H2EmptyDataFloodInvariant` · `WITNESS_H07_H2_EMPTY_DATA_FLOOD` |
| `H08` | `GHSA-q6cp-qfwq-4gcv` | Slot B · RFC 9113 [4, 5] | `h2/src/codec/framed_read.rs` (`calc_max_continuation_frames` flood cap) | `H2ContinuationFloodSafe`, `H2ContinuationInvariant` · `WITNESS_H08_H2_CONTINUATION_FLOOD` |
| `H09` | `GHSA-8r5v-vm4m-4g25` | Slot B · RFC 9113 [4] | `h2/src/proto/streams/counts.rs` (`max_local_error_reset_streams`) | `H2LocalErrorResetCapSafe`, `H2ResetBudgetInvariant` · `WITNESS_H09_H2_LOCAL_ERROR_RESET_FLOOD` |
| `H10` | `CVE-2023-26964` (`GHSA-f8vr-r385-rh5r`) | Slot B · RFC 9113 [4] | `h2/src/proto/streams/recv.rs` (`max_pending_accept_reset_streams`) | `H2RemotePendingResetSafe`, `H2StreamReclaimInvariant` · `WITNESS_H10_H2_PENDING_RESET_RECLAMATION` |
| `H11` | `CVE-2020-25574` (`GHSA-x7vr-c387-8w57`, `CVE-2019-25008`) | Slot C · `http` | `http/src/header/map.rs` (`MAX_SIZE = 32768`, `usable = 24576`) | `HeaderMapReserveSafe` · `WITNESS_H11_HEADERMAP_RESERVE_OVERFLOW` |
| `H12` | `CVE-2019-25009` (`GHSA-6rhx-hqxm-8p36`) | Slot C · `http` | `http/src/header/map.rs` (`HeaderMap::drain` upfront `set_len(0)`) | `HeaderMapDrainLinearSafe`, `HeaderMapDrainInvariant` · `WITNESS_H12_HEADERMAP_DRAIN_DOUBLE_FREE` |

---

## 3. Pure-`Init` Lean `4.37.0` Architecture & Exact Per-Module Axiom Audit

All `51` positive Lean modules under `lean/` (`50` project-owned + `1` verbatim vendored
`lean/Vendor/ConstellationCoreSingle.lean`, `119/119` Lake jobs) build under `leanprover/lean4:v4.37.0` [1]
with `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`, `0` Mathlib dependencies,
`0 sorry`, and `0 native_decide`.

### 3.1 Consuming `ConstellationCore v1.5.0` (`6` Pillars, `36` Canon Refs)

`lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, commit `a48bb7a7f45f06b4008528ef8910ff870c16e7d2`,
`225,993 B`, `5,019` raw lines / `4,109` stripped code LOC, SHA-256
`81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`, `PIN_VERIFIED`) is vendored
verbatim and consumed across six pillars (`rc trust-audit reuse-audit`: `36` canon references, `0`
duplicates, `0` errors):

- **`ConstellationCore.Protocol` (`8` refs):** Operational `TransSys`, `Reachable`, and
  `InvPreserved` proving six clean transition systems (`HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ConnCleanSys_safe`,
  `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2EmptyDataCleanSys_safe`,
  `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ContinuationCleanSys_safe`,
  `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ResetBudgetCleanSys_safe`,
  `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamReclaimCleanSys_safe`,
  `HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapDrainCleanSys_safe`), their six reverted
  counterexample systems, and the unified reachability theorem
  `HyperCodeCert.Proofs.Compositional.hyper_joint_reachability_safe`.
- **`ConstellationCore.CertComb` (`7` refs):** Compositional multi-predicate certificates
  (`HyperCodeCert.Proofs.SlotAH1FramingSmuggling.checkHeaderSpansBatch_sound`,
  `HyperCodeCert.Proofs.Compositional.hyper_all_twelve_tier1_specs_hold`,
  `HyperCodeCert.Proofs.Compositional.hyper_h1_h2_http_pipeline_composition`).
- **`ConstellationCore.ByteSec` (`6` refs):** RFC 9110 `DIGIT` / `VCHAR` / CRLF-exclusion bridges
  (`HyperCodeCert.Proofs.SlotAH1FramingSmuggling.parseContentLengthDigits_rejects_crlf`,
  `HyperCodeCert.Proofs.SlotAH1FramingSmuggling.headerValueBytesGate_implies_noCrLf`,
  `HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ServerDualFraming_clTeExclusive_bridge`).
- **`ConstellationCore.PairwiseWitness` (`6` refs):** Strictly increasing HTTP/2 client stream IDs
  (`HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamIdsStrictlyIncreasing_sound`), distinct
  drained `HeaderMap` slots
  (`HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.drainedSlotsDistinct_sound`), and pairwise
  vector integrity (`HyperCodeCert.Proofs.Compositional.hyper_pairwise_vector_integrity`).
- **`ConstellationCore.WireJson` (`5` refs):** Big-endian HTTP/2 9-byte frame header round-trip
  (`HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.decodeH2FrameHeader_encode_roundtrip`,
  `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2FrameSizeValid_sound`), JSON CRLF hygiene
  (`HyperCodeCert.Proofs.Compositional.hyper_wire_frame_and_json_crlf_hygiene`), and deterministic
  `EmitGoldenVectors.lean` JSON output.
- **`ConstellationCore.MemLayout` (`4` refs):** Initialized header-index slice bounds (`H06`,
  `HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1HeaderIndicesInitGate_safe`) and bounded
  power-of-two `HeaderMap` capacity reservation (`H11`,
  `HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapTryReserve_safe`).

### 3.2 Exact Per-Module Axiom Table (`lean/VerifyAxioms.lean`)

Every project-owned public theorem is pinned via `#guard_msgs (whitespace := lax) in #print axioms`
in `lean/VerifyAxioms.lean` and locked verbatim against this table in `tests/test_hyper_codecert.py`:

| Module / Namespace | Public Theorems | Exact Axiom Footprint (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`) |
| :--- | :---: | :--- |
| `HyperCodeCert.Proofs.SlotAH1FramingSmuggling` | `15` | `8` `[]`, `7` `[propext]` |
| `HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim` | `13` | `12` `[]`, `1` `[propext]` |
| `HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety` | `6` | `4` `[]`, `2` `[propext]` |
| `HyperCodeCert.Proofs.Compositional` | `5` | `1` `[]`, `4` `[propext]` |
| `HyperCodeCert.Spec.VectorSchema` | `13` | `12` `[]`, `1` `[propext]` |
| `HyperCodeCert.BugInjection.Historical.*` (`H01`–`H12`) | `83` | `77` `[]`, `6` `[propext]` |
| `HyperCodeCert.BugInjection` (`All.lean`) | `1` | `0` `[]`, `1` `[propext]` (`HyperCodeCert.BugInjection.all_twelve_reversions_disproved`) |
| **Project-Owned Public Total (`VerifyAxioms.lean`)** | **136** | **114** `[]` · **22** `[propext]` · **0** other |
| Vendored `ConstellationCoreSingle.lean` (`v1.5.0`) | `254` | Pure-`Init` shared canon (`+51` private canon lemmas) |
| **Repository Public Theorem Total** | **390** | `0` Mathlib, `0 sorry`, `0 native_decide` |
| Palomar `lean/Challenge.lean` (`comparator.json`) | `44` `example`s · `57` pins | `41` `[]`, `16` `[propext]`; **5/5** kernels `KERNEL_PARANOID` (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) |
| Lowercase Negative Controls (`lean/neg/neg_01..12.lean`) | **12 / 12** rejected (`rc = 1`) | Genuine kernel refutations (`0` syntax/import errors, `0` uppercase `Neg*`) |

---

## 4. Live Safe-Rust Differential Parity & Isolated CVE-Reintroduction

### 4.1 `156/156` Bit-Exact Parity Against Live `hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0`

`lean/EmitGoldenVectors.lean` evaluates all twelve models directly inside Lean `4.37.0`
(`HyperCodeCert.Spec.VectorSchema.allGoldenVectors_length`) and emits `156` deterministic golden
vectors (`13` vectors per advisory across `H01`–`H12`; `95` accept / `61` reject) to
`artifacts/golden_vectors.json` (SHA-256
`51595d50b695a89779b7a6dd7a84e7234ded52f7fa0248ce34863e8ac84b95c9`).
`harness/tests/golden_vectors_parity.rs` (`#![forbid(unsafe_code)]`, `[patch.crates-io]` redirecting
`h2` and `http` directly to `third_party/{h2,http}` alongside `third_party/hyper`) exercises live
unmodified upstream APIs over in-memory `tokio::io::duplex` streams and `HeaderMap` instances
(**12/12 `direct_public_crate_api`**, `0` inline stubs, `0` `build.rs` source extractions):

- **Agreement:** **`156 / 156`** (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`,
  `0` mismatches; `H12` contributes `13/13` accept rows verifying clean linear ownership across
  partial/full drain and `mem::forget` combinations, while its violation branch is enforced by
  `neg_12_h12_drain_double_drop.lean`, `HyperCodeCert.BugInjection.Historical.H12.buggy_not_safe`,
  and `patches/H12.diff`).
- **Clean Witness Baseline & Safety:** **`12 / 12`** witness tests pass on clean upstream crates,
  **`0`** `unsafe` occurrences in `harness/`, **`zero_day_embargo_triggered = false`**,
  verdict **`PASS_EXACT_PARITY`**.

### 4.2 Isolated `TemporaryDirectory()` `12/12` CVE-Reintroduction & Disjoint Harbor Seeds

Running `rc trust-audit cve-reintro . --spec artifacts/cve_reintro_spec.json --pretty` reverts each
surgical patch (`patches/H01.diff`..`patches/H12.diff`) inside an ephemeral `TemporaryDirectory()`,
cleans only the mutated local crates (`hyper`, `h2`, `http`, `hyper-codecert-harness`) with a
unique `HYPER_CODECERT_REBUILD_NONCE`, and confirms **`12 / 12` `PASS_BUG_CAUGHT`** (`exit_code = 101`
across all 12 cases, `failed_cases = 0`, **`live_repo_unchanged = true`**, `W3 r = 1.0`;
`artifacts/rc_cve_reintro_receipt.json`).

In addition, `scripts/emit_exports.py` emits:
- **`artifacts/hf_bug_injection_export.json`:** `12` schema-homogeneous v1.3 Rust bug-injection rows
  (`H01`–`H12`, `language = "rust"`, `license = "MIT"`, `embargo_status = "clear_public_patched_upstream"`,
  3-way LF `patch_sha256` parity).
- **`artifacts/codecert_bench_seeds.json`:** `4` strictly disjoint Harbor 1.3 benchmark seeds (`0`
  advisory, GHSA, or file overlap with `H01`–`H12`; all `13` `target_symbols` live-verified at
  pinned HEAD):
  - **`S1` (`HYPER-HARDENING-H2-FLOW-WINDOW`, `h2/src/proto/streams/flow_control.rs`):** Checked `i32` flow-control window overflow guard (`inc_window`, `decrease_by`, `add`, `MAX_WINDOW_SIZE`).
  - **`S2` (`HYPER-HARDENING-H2-HPACK-ABUSE`, `h2/src/frame/headers.rs`):** HPACK decoded header-list abuse ceiling (`load_hpack`, `MAX_HEADER_LIST_ABUSE_MULTIPLIER`, `HeaderListWayTooLarge`).
  - **`S3` (`HYPER-HARDENING-HTTP-URI-AUTHORITY`, `http/src/uri/authority.rs`):** URI authority bracket/empty-host rejection (`parse`, `validate_authority_bytes`, `MismatchedBrackets`, `EmptyAfterAt`).
  - **`S4` (`HYPER-HARDENING-H1-TRAILER-FILTER`, `hyper/src/proto/h1/encode.rs`):** HTTP/1.1 chunked trailer forbidden-field filter (`encode_trailers`, `is_valid_trailer_field`).

---

## 5. Anti-Goodhart Dual-TCB Summary & Limitations

Post-freeze Dual-TCB auditing (`scripts/trust_audit.py boundary --repo . --self-test --write artifacts/trust_boundary_report.json`,
`62` code files; full breakdown and `+52`-LOC `rc trust-audit boundary` reconciliation in
[`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md)) establishes:

- **Stratum 1 — Tier-1 Security Spec (`SecuritySpec.lean`, `0` imports):** **`93`** LOC
  (**`1.2969%`** of `7,171` project-owned LOC `<= 5.00%` and `< 1.40%` target; `0` Lean holes, `0`
  Rust `unsafe`, `0` Python forbidden calls).
- **Stratum 2 — Tier-2 Executable Models (`4` files):** **`909`** LOC (`12.6761%`; combined Tier-1 +
  Tier-2 manual audit surface = `1,002 / 7,171 = 13.9729%`).
- **Stratum 3 — Disjoint Lean Proofs (`45` files):** **`2,446`** LOC (`34.1096%`).
- **Stratum 4 — Safe Host Code (`4` Rust `1,207` LOC + `7` Python `2,516` LOC):** **`3,723`** LOC (`51.9174%`).
- **4-Strata Project-Owned Sum:** `93 + 909 + 2,446 + 3,723 = 7,171` LOC (`100.0000%`,
  `anti_goodhart_vendor_excluded = true`).
- **5-Strata Full-Repo Sum (+ Stratum 5 Vendored Canon `4,109` LOC):** **`11,280`** LOC
  (informational full-repo Tier-1 ratio `0.8245%`), plus `13/13` hard-negative self-test checks passing.

**Limitations:** (1) Lean proofs verify source-level protocol and ownership models rather than LLVM
machine code emitted by `rustc`; compiler codegen, `tokio`, `bytes`, `httparse`, and OS networking
remain in the execution TCB. (2) `156/156` differential parity and `12/12` TempDir CVE-reintroduction
kills empirically bind Tier-2 models to compiled `hyper`/`h2`/`http`, rather than forming an automatic
Rust-MIR-to-Lean syntactic refinement proof. (3) For `H03` (`u64::MAX` chunk-size boundary),
unbounded `2^64`-byte payload allocation is infeasible in memory, so live parity verifies both exact
wrapping overflow rejection (`10000000000000000` -> `InvalidData` overflow error) and small valid
chunk boundaries while Lean proves universal checked arithmetic across all `Nat` inputs. (4) For
`H06` (`GHSA-f67m-9j94-qv9j`), `SecuritySpec.lean` models all three `MaybeUninit<HeaderIndices>`
initialization bounds (`headersLen <= slotCap`, `nameLen < 65536`, `nameStart + nameLen <= bufLen`)
and `scripts/audit_live_hyper.py` verifies `MaybeUninit<HeaderIndices>` and
`parse_request_with_uninit_headers` in live `hyper v1.13.1`, while `patches/H06.diff` and
`BugInjection/Historical/H06` revert strictly the `< 65536` name-length guard in
`record_header_indices` to elicit a deterministic safe-Rust witness failure without introducing
undefined behavior (`mem::uninitialized`). (5) Timing side channels, TLS termination layers, HTTP/3
(QUIC), and proxy topologies external to Hyperium are outside scope.

---

## References

[1] L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, 2021. DOI: `https://doi.org/10.1007/978-3-030-79876-5_37`

[2] R. Fielding, M. Nottingham, and J. Reschke, "HTTP Semantics," IETF RFC 9110, June 2022. DOI: `https://doi.org/10.17487/RFC9110`

[3] R. Fielding, M. Nottingham, and J. Reschke, "HTTP/1.1," IETF RFC 9112, June 2022. DOI: `https://doi.org/10.17487/RFC9112`

[4] M. Thomson and C. Benfield, "HTTP/2," IETF RFC 9113, June 2022. DOI: `https://doi.org/10.17487/RFC9113`

[5] R. Peon and H. Ruellan, "HPACK: Header Compression for HTTP/2," IETF RFC 7541, May 2015. DOI: `https://doi.org/10.17487/RFC7541`

---

## Attribution & Non-Affiliation Disclaimer

Independent personal research by **Jordan D. Endres** (`Independent Researcher`, Madison, WI ·
ORCID `0009-0007-1081-324X` · [`jordanendres.com`](https://jordanendres.com)) with AI assistance
from **Gemini 4 Neon (XHigh)**; all Pure-`Init` Lean `4.37.0` proofs, `BugInjection/` disproofs,
`lean/neg/` kernel refutations, live `#![forbid(unsafe_code)]` Rust differential parity runs,
isolated `TemporaryDirectory()` CVE-reintroduction runs, and `5/5` independent kernel replays were
independently machine-verified. Not affiliated with, endorsed by, or sponsored by the Hyperium
(`hyper`, `h2`, `http`) maintainers or contributors, Google LLC, Google DeepMind, Alphabet Inc., or
Springer Nature / Nature Portfolio.
