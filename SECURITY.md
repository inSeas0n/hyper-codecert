# Security Policy

## Scope

`HyperCodeCert` (`hyper-codecert`) is a defensive formal verification and
bug-reintroduction benchmark suite targeting already-patched historical CVEs and
GHSAs in the Hyperium Rust HTTP stack pinned read-only at official release tags:

- `hyperium/hyper` `v1.13.1` (`16ac4b5f42b0933d95ae9782c635d5d4c7173afc`, `MIT`)
- `hyperium/h2` `v0.4.21` (`d1a9b403a6fc180c47e720274ad8f819d5187716`, `MIT`)
- `hyperium/http` `v1.6.0` (`91b02a18413b9fe27eab7c1978953abb6445be7d`, `MIT OR Apache-2.0`)

All twelve core cases (`H01`–`H12`) correspond exclusively to publicly disclosed,
upstream-remediated advisories, and all four disjoint Harbor seeds (`S1`–`S4`)
target documented defensive protocol invariants. This repository contains zero
exploit payloads, zero crash/DoS generators, and zero unpatched zero-day
disclosures (`status: "CLEAR_PUBLIC_PATCHED_UPSTREAM"`,
`auto_embargo_latched: false`).

## Reporting Upstream Hyperium (`hyper`, `h2`, `http`) Vulnerabilities

If you discover a new or unpatched security vulnerability in `hyper`, `h2`, or
`http` itself, please report it privately to the upstream Hyperium maintainers
using GitHub's Private Vulnerability Reporting channels per upstream security
policy:

- **`hyper` Private Vulnerability Reporting:** https://github.com/hyperium/hyper/security/advisories/new
- **`h2` Private Vulnerability Reporting:** https://github.com/hyperium/h2/security/advisories/new
- **`http` Private Vulnerability Reporting:** https://github.com/hyperium/http/security/advisories/new
- **Upstream Hyperium Security Overview:** https://github.com/hyperium/hyper/security

Do **not** open a public GitHub issue or public pull request for an unpatched
upstream Hyperium vulnerability.

## Reporting Issues in This Verification Suite

For bugs in the Lean 4 specifications, proofs, `#![forbid(unsafe_code)]` Rust
parity harnesses, or audit scripts in this repository, please contact Jordan D.
Endres via https://jordanendres.com or open an issue on this repository once
published.
