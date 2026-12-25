/-
  HyperCodeCert.Spec.SecuritySpec — Tier-1 Declarative Security Specification
  Targets: hyperium/hyper v1.13.1 (MIT) + hyperium/h2 v0.4.21 (MIT) + hyperium/http v1.6.0 (MIT OR Apache-2.0)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 imports, anti-tautology, strictly <= 5% project LOC).
-/

namespace HyperCodeCert.Spec

/-- Maximum unsigned 64-bit integer (`2^64 - 1`). -/
def U64_MAX : Nat := 18446744073709551615

/-- Maximum `http::HeaderMap` raw table capacity (`1 << 15 = 32768`). -/
def HEADERMAP_MAX_SIZE : Nat := 32768

/-- Declarative predicate: non-empty `Transfer-Encoding` sequence ends with `chunked` (`true`). -/
def teEndsWithChunked : List Bool → Prop
  | [] => False
  | [b] => b = true
  | _ :: b :: rest => teEndsWithChunked (b :: rest)

/-- Declarative predicate: every byte is an ASCII decimal digit (`0x30..0x39`). -/
def allAsciiDigits : List Nat → Prop
  | [] => True
  | b :: rest => (48 ≤ b ∧ b ≤ 57) ∧ allAsciiDigits rest

/-- Exact unbounded base-10 value of an ASCII digit byte list. -/
def decimalValue : List Nat → Nat → Nat
  | [], acc => acc
  | b :: rest, acc => decimalValue rest (acc * 10 + (b - 48))

/-- Declarative RFC 9110 / `http::HeaderValue` byte validity (HTAB, SP..`~`, optional obs-text `>= 128`). -/
def validHeaderByte (allowOpaque : Bool) (b : Nat) : Prop :=
  b = 9 ∨ (32 ≤ b ∧ b ≤ 126) ∨ (allowOpaque = true ∧ 128 ≤ b ∧ b ≤ 255)

/-- Declarative predicate: every byte in a header value satisfies `validHeaderByte`. -/
def allValidHeaderBytes (allowOpaque : Bool) : List Nat → Prop
  | [] => True
  | b :: rest => validHeaderByte allowOpaque b ∧ allValidHeaderBytes allowOpaque rest

/-- H01a (`CVE-2020-35863`, `hyper/src/proto/h1/role.rs`): when both `Transfer-Encoding` and
    `Content-Length` appear on a server request, `Content-Length` is stripped and keep-alive is disabled. -/
def H1ServerDualFramingSafe (fn : Bool → Bool → Bool × Bool) : Prop :=
  ∀ hasTe hasCl,
    (hasTe = true → hasCl = true → fn true true = (true, false)) ∧
    (hasTe = false → fn false hasCl = (false, true)) ∧
    (hasTe = true → hasCl = false → fn true false = (false, true))

/-- H01b (`CVE-2020-35863`, `hyper/src/proto/h1/role.rs`): client `GET`/`HEAD`/`CONNECT` requests
    with unknown body length and no explicit framing headers never emit a chunked request body. -/
def H1ClientGetUnknownBodySafe (fn : Bool → Bool → Bool → Bool) : Prop :=
  ∀ isBodyless hasTe hasCl,
    (isBodyless = true → hasTe = false → hasCl = false → fn true false false = false) ∧
    (hasTe = true → fn isBodyless true hasCl = true) ∧
    (isBodyless = false → hasTe = false → hasCl = false → fn false false false = true) ∧
    (hasTe = false → hasCl = true → fn isBodyless false true = false)

/-- H01c (`CVE-2020-35863`): operational reachability safety property for the HTTP/1.1 connection
    dual-framing and pipelining state machine. -/
def H1ConnDesyncInvariant (dualHeaderExposed reusedAfterDual : Bool) : Prop :=
  dualHeaderExposed = false ∧ reusedAfterDual = false

/-- H02 (`CVE-2021-21299`, `hyper/src/proto/h1/role.rs`): HTTP/1.1 server rejects any request
    carrying `Transfer-Encoding` whose final encoding is not `chunked` (including multi-TE). -/
def H1MultiTeChunkedSafe (fn : List Bool → Bool) : Prop :=
  ∀ tes,
    (tes = [] → fn [] = true) ∧
    (tes ≠ [] → ¬ teEndsWithChunked tes → fn tes = false) ∧
    (teEndsWithChunked tes → fn tes = true)

/-- H03 (`CVE-2021-32714`, `hyper/src/proto/h1/decode.rs`): chunked hex accumulator step uses
    checked arithmetic, rejecting invalid digits and `u64` overflow without wraparound. -/
def ChunkHexStepSafe (fn : Nat → Nat → Option Nat) : Prop :=
  ∀ acc digit,
    ((16 ≤ digit ∨ U64_MAX < acc * 16 + digit) → fn acc digit = none) ∧
    (digit < 16 → acc * 16 + digit ≤ U64_MAX → fn acc digit = some (acc * 16 + digit))

/-- H04 (`CVE-2021-32715`, `hyper/src/headers.rs`): `Content-Length` parsing requires non-empty
    RFC 9110 `1*DIGIT` bytes fitting in `u64` (rejecting `+`, `-`, CRLF, and overflow). -/
def ContentLengthDigitsSafe (fn : List Nat → Option Nat) : Prop :=
  ∀ bs,
    ((bs = [] ∨ ¬ allAsciiDigits bs ∨ U64_MAX < decimalValue bs 0) → fn bs = none) ∧
    (bs ≠ [] → allAsciiDigits bs → decimalValue bs 0 ≤ U64_MAX → fn bs = some (decimalValue bs 0))

/-- H05 (`CVE-2017-18587`, `http/src/header/value.rs`): `HeaderValue` constructors reject CR, LF,
    NUL, DEL, and all CTL bytes (except HTAB) preventing HTTP response/request splitting. -/
def HeaderValueBytesSafe (fn : Bool → List Nat → Bool) : Prop :=
  ∀ allowOpaque bs,
    (¬ allValidHeaderBytes allowOpaque bs → fn allowOpaque bs = false) ∧
    (allValidHeaderBytes allowOpaque bs → fn allowOpaque bs = true)

/-- H06 (`GHSA-f67m-9j94-qv9j`, `hyper/src/proto/h1/role.rs`): HTTP/1.1 parser records initialized
    `MaybeUninit<HeaderIndices>` strictly within `slotCap`, header-name length `< 65536`, and buffer bounds. -/
def H1HeaderIndicesInitSafe (fn : Nat → Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ headersLen slotCap nameStart nameLen bufLen,
    ((slotCap < headersLen ∨ 65536 ≤ nameLen ∨ bufLen < nameStart + nameLen) → fn headersLen slotCap nameStart nameLen bufLen = false) ∧
    (headersLen ≤ slotCap → nameLen < 65536 → nameStart + nameLen ≤ bufLen → fn headersLen slotCap nameStart nameLen bufLen = true)

/-- H07 (`GHSA-q83h-524g-xf6h`, `h2/src/proto/streams/counts.rs`): non-final empty `DATA` frames
    are capped at `maxEmpty` across connection lifetime (`GOAWAY(ENHANCE_YOUR_CALM)` above cap). -/
def H2EmptyDataGateSafe (fn : Nat → Nat → Bool) : Prop :=
  ∀ chargedCount maxEmpty,
    (maxEmpty < chargedCount → fn chargedCount maxEmpty = false) ∧
    (chargedCount ≤ maxEmpty → fn chargedCount maxEmpty = true)

/-- H07b (`GHSA-q83h-524g-xf6h`): operational reachability safety for empty `DATA` flood accounting. -/
def H2EmptyDataFloodInvariant (chargedCount maxEmpty : Nat) (floodBreached : Bool) : Prop :=
  chargedCount ≤ maxEmpty ∧ floodBreached = false

/-- H08 (`GHSA-q6cp-qfwq-4gcv`, `h2/src/codec/framed_read.rs`): non-final `CONTINUATION` frames
    on a partial header block are bounded by `maxCont` before `END_HEADERS`. -/
def H2ContinuationFloodSafe (fn : Bool → Nat → Nat → Bool) : Prop :=
  ∀ isEndHeaders curCount maxCont,
    (isEndHeaders = true → fn true curCount maxCont = true) ∧
    (isEndHeaders = false → maxCont < curCount + 1 → fn false curCount maxCont = false) ∧
    (isEndHeaders = false → curCount + 1 ≤ maxCont → fn false curCount maxCont = true)

/-- H08b (`GHSA-q6cp-qfwq-4gcv`): operational reachability safety for `CONTINUATION` header-block floods. -/
def H2ContinuationInvariant (contCount maxCont : Nat) (floodBreached : Bool) : Prop :=
  contCount ≤ maxCont ∧ floodBreached = false

/-- H09 (`GHSA-8r5v-vm4m-4g25`, `h2/src/proto/streams/{counts,streams}.rs`): library-generated
    protocol-error `RST_STREAM` frames are strictly bounded by `maxLocalResets`. -/
def H2LocalErrorResetCapSafe (fn : Nat → Nat → Bool) : Prop :=
  ∀ curResets maxResets,
    (maxResets ≤ curResets → fn curResets maxResets = false) ∧
    (curResets < maxResets → fn curResets maxResets = true)

/-- H09b (`GHSA-8r5v-vm4m-4g25`): operational reachability safety for local error-reset budget. -/
def H2ResetBudgetInvariant (localResets maxResets : Nat) (budgetBreached : Bool) : Prop :=
  localResets ≤ maxResets ∧ budgetBreached = false

/-- H10 (`CVE-2023-26964`, `h2/src/proto/streams/{recv,counts}.rs`): remotely reset pending-accept
    streams are bounded by `maxRemoteResets`, preserving stream-reclamation conservation. -/
def H2RemotePendingResetSafe (fn : Bool → Nat → Nat → Bool) : Prop :=
  ∀ isPendingAccept curRemoteResets maxRemoteResets,
    (isPendingAccept = true → maxRemoteResets ≤ curRemoteResets → fn true curRemoteResets maxRemoteResets = false) ∧
    (isPendingAccept = true → curRemoteResets < maxRemoteResets → fn true curRemoteResets maxRemoteResets = true) ∧
    (isPendingAccept = false → fn false curRemoteResets maxRemoteResets = true)

/-- H10b (`CVE-2023-26964`): operational reachability conservation for active and reset-pending streams. -/
def H2StreamReclaimInvariant (activeStreams maxConcurrent pendingResets maxPendingResets : Nat) (reclaimBreached : Bool) : Prop :=
  activeStreams ≤ maxConcurrent ∧ pendingResets ≤ maxPendingResets ∧
  activeStreams + pendingResets ≤ maxConcurrent + maxPendingResets ∧ reclaimBreached = false

/-- H11 (`CVE-2020-25574`, `http/src/header/map.rs`): `HeaderMap::try_reserve` guarantees
    overflow-free power-of-two capacity bounded by `HEADERMAP_MAX_SIZE = 32768`. -/
def HeaderMapReserveSafe (fn : Nat → Nat → Nat → Option Nat) : Prop :=
  ∀ curLen additional wordBound,
    (∀ rawCap, fn curLen additional wordBound = some rawCap →
      curLen + additional ≤ wordBound ∧ rawCap ≤ HEADERMAP_MAX_SIZE ∧
      (rawCap = 0 ∨ (0 < rawCap ∧ ∃ k, rawCap = 2 ^ k)) ∧ curLen + additional ≤ rawCap - rawCap / 4) ∧
    ((wordBound < curLen + additional ∨ HEADERMAP_MAX_SIZE < (curLen + additional) + (curLen + additional) / 3) → fn curLen additional wordBound = none) ∧
    ((curLen + additional) + (curLen + additional) / 3 ≤ wordBound → (curLen + additional) + (curLen + additional) / 3 ≤ HEADERMAP_MAX_SIZE → ∃ rawCap, fn curLen additional wordBound = some rawCap)

/-- H12a (`CVE-2019-25009`, `http/src/header/map.rs`): `HeaderMap::drain` immediately zeroes
    `entries.len` so moved-out elements are never dropped twice on iterator leak or panic. -/
def HeaderMapDrainLinearSafe (fn : Nat → Nat → Nat → Bool) : Prop :=
  ∀ postDrainEntriesLen movedCount droppedByMapCount,
    ((postDrainEntriesLen ≠ 0 ∨ (0 < movedCount ∧ 0 < droppedByMapCount)) → fn postDrainEntriesLen movedCount droppedByMapCount = false) ∧
    (postDrainEntriesLen = 0 → droppedByMapCount = 0 → fn 0 movedCount 0 = true)

/-- H12b (`CVE-2019-25009`): operational reachability safety for `HeaderMap::drain` linear ownership. -/
def HeaderMapDrainInvariant (doubleDropped : Bool) : Prop :=
  doubleDropped = false

end HyperCodeCert.Spec
