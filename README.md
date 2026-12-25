<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="HyperCodeCert v1.0.0: Pure-Init Lean 4.37.0 and Safe Rust Real-Code Formal Verification Suite for hyperium/hyper v1.13.1, h2 v0.4.21, and http v1.6.0" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`pingora-codecert`](https://doi.org/10.5281/zenodo.25470156) · [`rustls-codecert`](https://doi.org/10.5281/zenodo.25451905) · [`undici-codecert`](https://doi.org/10.5281/zenodo.25631995) · [`russh-codecert`](https://doi.org/10.5281/zenodo.25631993) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

# HyperCodeCert: Pure-Init Lean 4.37.0 & Safe Rust Verification for `hyper` (`v1.13.1`), `h2` (`v0.4.21`) & `http` (`v1.6.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25638132.svg)](https://doi.org/10.5281/zenodo.25638132) [![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Rust Parity](https://img.shields.io/badge/Safe%20Rust%20Parity-156%2F156%20(r%3D1.0)-7C3AED)](artifacts/rust_parity_receipt.json)
[![CVE Reintro](https://img.shields.io/badge/TempDir%20CVE--Reintro-12%2F12%20Caught-0D7A44)](artifacts/rc_cve_reintro_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.2969%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`)
formal verification and `BugInjection/` disproof suite targeting **`hyperium/hyper v1.13.1`** (`16ac4b5f42b0`,
`MIT`), **`hyperium/h2 v0.4.21`** (`d1a9b403a6fc`, `MIT`), and **`hyperium/http v1.6.0`** (`91b02a18413b`,
`MIT OR Apache-2.0`). Consumes verbatim **`ConstellationCore v1.5.0`** (`6` pillars, `36` refs) and
exercises unmodified crates under `#![forbid(unsafe_code)]` Rust (`12/12` direct public APIs, `PASS_EXACT_PARITY`,
`CLEAR_PUBLIC_PATCHED_UPSTREAM`).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Proof Tower (`lean/`)** | **119 / 119** Lake jobs (`51` positive modules: `50` project + `1` vendored `ConstellationCore v1.5.0`), **136** project public theorems (`114 []`, `22 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **254** canon = **390** public total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **44** anonymous `example`s, **57** `#guard_msgs` pins (`41 []`, `16 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Live Safe-Rust Differential Parity** | **156 / 156** Lean-emitted vectors (`95` accept / `61` reject, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `0` `unsafe`, `12/12` direct public crate APIs) | [`artifacts/rust_parity_receipt.json`](artifacts/rust_parity_receipt.json) · [`harness/tests/golden_vectors_parity.rs`](harness/tests/golden_vectors_parity.rs) |
| **`BugInjection/` & Isolated CVE-Reintro** | **12 / 12** constructive disproofs (`0 sorry`) + **12 / 12 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`, `W3 r = 1.0`) | [`artifacts/rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) · [`patches/`](patches/) |
| **Anti-Goodhart Dual TCB (`62` Code Files)** | **Tier-1:** `93` LOC (**`1.2969%`** `<= 5.00%` of `7,171` project LOC) · **Tier-2:** `909` LOC · **Proofs:** `2,446` LOC · **Safe Host:** `3,723` LOC · **Vendor (`4,109` LOC):** excluded (`11,280` full-repo, `0.8245%`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Disjoint Exports** | **12 / 12** lowercase `lean/neg/neg_01..12.lean` kernel refutations (`rc = 1`); **13 / 13** hard-negative `trust_audit` self-tests; **22** pinned upstream files; **12** v1.3 HF rows + **4** disjoint Harbor seeds (`S1`–`S4`, `0` overlap) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`docs/REPORT.md`](docs/REPORT.md) |

## `12 / 12` Certified Historical Advisory Matrix (`H01`–`H12`)

| ID | Advisory / CVE | Pinned Crate & Target | `WITNESS_*` Token (`12/12` Caught) |
| :---: | :--- | :--- | :--- |
| `H01` | `CVE-2020-35863` (`GHSA-h3qr-rq2j-74w4`) | `hyper/src/proto/h1/role.rs` (dual TE+CL & GET body) | `WITNESS_H01_TE_CL_GET_SMUGGLING` |
| `H02` | `CVE-2021-21299` (`GHSA-6hfq-h8hq-87mf`) | `hyper/src/proto/h1/role.rs` (multi-TE non-final chunked) | `WITNESS_H02_MULTI_TE_NONFINAL_CHUNKED` |
| `H03` | `CVE-2021-32714` (`GHSA-5h46-h7hh-c6x9`) | `hyper/src/proto/h1/decode.rs` (`u64` chunk overflow) | `WITNESS_H03_CHUNK_SIZE_U64_OVERFLOW` |
| `H04` | `CVE-2021-32715` (`GHSA-f3pg-qwvg-p99c`) | `hyper/src/headers.rs` (`+`-prefixed `Content-Length`) | `WITNESS_H04_CONTENT_LENGTH_PLUS_PREFIX` |
| `H05` | `CVE-2017-18587` (`GHSA-q89x-f52w-6hj2`) | `http/src/header/value.rs` (CR/LF header splitting) | `WITNESS_H05_HEADER_CRLF_SPLITTING` |
| `H06` | `GHSA-f67m-9j94-qv9j` | `hyper/src/proto/h1/role.rs` (`MaybeUninit` header bounds) | `WITNESS_H06_H1_PARSER_HEADER_BOUNDS_INIT` |
| `H07` | `GHSA-q83h-524g-xf6h` | `h2/src/proto/streams/counts.rs` (empty `DATA` flood) | `WITNESS_H07_H2_EMPTY_DATA_FLOOD` |
| `H08` | `GHSA-q6cp-qfwq-4gcv` | `h2/src/codec/framed_read.rs` (`CONTINUATION` flood) | `WITNESS_H08_H2_CONTINUATION_FLOOD` |
| `H09` | `GHSA-8r5v-vm4m-4g25` | `h2/src/proto/streams/counts.rs` (local error-reset cap) | `WITNESS_H09_H2_LOCAL_ERROR_RESET_FLOOD` |
| `H10` | `CVE-2023-26964` (`GHSA-f8vr-r385-rh5r`) | `h2/src/proto/streams/recv.rs` (pending-accept resets) | `WITNESS_H10_H2_PENDING_RESET_RECLAMATION` |
| `H11` | `CVE-2020-25574` (`GHSA-x7vr-c387-8w57`) | `http/src/header/map.rs` (`HeaderMap` reserve cap) | `WITNESS_H11_HEADERMAP_RESERVE_OVERFLOW` |
| `H12` | `CVE-2019-25009` (`GHSA-6rhx-hqxm-8p36`) | `http/src/header/map.rs` (`HeaderMap::drain` ownership) | `WITNESS_H12_HEADERMAP_DRAIN_DOUBLE_FREE` |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`hyper-codecert/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
python scripts/trust_audit.py boundary --repo . --self-test --pretty
python scripts/verify_all.py --strict
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, disproofs, negative controls, `#![forbid(unsafe_code)]` Rust parity runs, isolated TempDir CVE-reintro runs, and `5/5` kernel replays were independently machine-verified.
- **Licenses:** Code [`MIT`](LICENSE) · Data [`CC0-1.0`](LICENSE-DATA-CC0) · Docs [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0). Upstream `hyper` (`MIT`), `h2` (`MIT`), `http` (`MIT OR Apache-2.0`).
- **Disclaimer:** Independent research by Jordan D. Endres; not affiliated with or endorsed by Hyperium (`hyper`/`h2`/`http`), Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
