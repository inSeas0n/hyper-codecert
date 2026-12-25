/-
  HyperCodeCert.Spec.SlotAH1FramingSmuggling — Tier-2 Executable Models for H01-H06
  Targets:
    - hyperium/hyper v1.13.1: src/proto/h1/role.rs, src/proto/h1/decode.rs, src/headers.rs
    - hyperium/http  v1.6.0:  src/header/value.rs
  Consumes ConstellationCore v1.5.0: ByteSec, Protocol, MemLayout, CertComb, PairwiseWitness.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.Spec.SlotAH1FramingSmuggling

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.Protocol
open ConstellationCore.MemLayout
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec

/-- Upper bound for `hyper::body::DecodedLength::checked_new` (`u64::MAX - 2`). -/
def DECODED_LENGTH_MAX : Nat := 18446744073709551613

/-- Maximum header name length permitted by `hyper` `record_header_indices` (`1 << 16`). -/
def H1_MAX_HEADER_NAME_BOUND : Nat := 65536

/-- H01a (`hyper/src/proto/h1/role.rs`, `Server::parse`):
    returns `(clStripped, keepAliveAllowed)` using `ConstellationCore.ByteSec.clTeExclusive`.
    When both `Transfer-Encoding` and `Content-Length` are present (`clTeExclusive = false`),
    `Content-Length` is stripped and keep-alive is disabled. -/
def h1ServerDualFraming (hasTe hasCl : Bool) : Bool × Bool :=
  let excl := clTeExclusive hasCl hasTe
  (!excl, excl)

/-- H01b (`hyper/src/proto/h1/role.rs`, `Client::set_length`):
    returns whether a client request with `BodyLength::Unknown` emits `Transfer-Encoding: chunked`.
    Bodyless methods (`GET`, `HEAD`, `CONNECT`) without explicit TE/CL emit `Encoder::length(0)`. -/
def h1ClientEmitChunked (isBodyless hasTe hasCl : Bool) : Bool :=
  match hasTe with
  | true => true
  | false =>
    match hasCl with
    | true => false
    | false => !isBodyless

/-- Operational state of an HTTP/1.1 server connection processing requests (`H01c`). -/
structure H1ConnState where
  keepAlive : Bool
  dualHeaderExposed : Bool
  reusedAfterDual : Bool
  requestsServed : Nat
  deriving Repr, DecidableEq

/-- Initial HTTP/1.1 connection state (keep-alive enabled, zero violations). -/
def h1ConnInit : H1ConnState :=
  { keepAlive := true, dualHeaderExposed := false, reusedAfterDual := false, requestsServed := 0 }

/-- Operational HTTP/1.1 request arrival step parameterized by a dual-framing policy.
    Violation observers (`dualHeaderExposed`, `reusedAfterDual`) are identical across clean and
    reverted systems so safety holds strictly due to the policy guard. -/
inductive H1ConnStep (policy : Bool → Bool → Bool × Bool) : H1ConnState → H1ConnState → Prop where
  | serveRequest (s : H1ConnState) (hasTe hasCl : Bool)
      (hAlive : s.keepAlive = true) :
      H1ConnStep policy s {
        keepAlive := (policy hasTe hasCl).2
        dualHeaderExposed := s.dualHeaderExposed || ((hasTe && hasCl) && !(policy hasTe hasCl).1)
        reusedAfterDual := s.reusedAfterDual || ((hasTe && hasCl) && (policy hasTe hasCl).2)
        requestsServed := s.requestsServed + 1
      }

/-- Clean HTTP/1.1 connection transition system (`ConstellationCore.Protocol.TransSys`). -/
def h1ConnCleanSys : TransSys H1ConnState :=
  { init := fun s => s = h1ConnInit, step := H1ConnStep h1ServerDualFraming }

/-- Operational safety invariant on `H1ConnState` lifting Tier-1 `H1ConnDesyncInvariant`. -/
def h1ConnSafeInv (s : H1ConnState) : Prop :=
  H1ConnDesyncInvariant s.dualHeaderExposed s.reusedAfterDual

/-- H02 (`hyper/src/proto/h1/role.rs`, `Server::parse`):
    tracks `(isTe, isTeChunked)` across every `Transfer-Encoding` header line, resetting
    `isTeChunked := false` whenever a non-chunked TE header follows `chunked`. -/
def h1TeFold : Bool → Bool → List Bool → Bool × Bool
  | isTe, isChunked, [] => (isTe, isChunked)
  | _, _, b :: rest => h1TeFold true b rest

/-- H02 decision: accepts iff either no `Transfer-Encoding` was sent or final TE is `chunked`. -/
def h1MultiTeChunkedGate (tes : List Bool) : Bool :=
  let st := h1TeFold false false tes
  (!st.1) || st.2

/-- H03 (`hyper/src/proto/h1/decode.rs`, `ChunkedState::read_start`/`read_size`):
    checked hex step using `ConstellationCore.MemLayout.mulFitsBound` + checked add. -/
def chunkHexStep (acc digit : Nat) : Option Nat :=
  if Nat.blt digit 16 then
    if mulFitsBound acc 16 U64_MAX then
      let shifted := acc * 16
      if Nat.ble digit (U64_MAX - shifted) then
        some (shifted + digit)
      else
        none
    else
      none
  else
    none

/-- ASCII hex byte decoder (`0..9`, `a..f`, `A..F`) -> `Option Nat` (`0..15`). -/
def decodeHexByte (b : Nat) : Option Nat :=
  if Nat.ble 48 b && Nat.ble b 57 then some (b - 48)
  else if Nat.ble 97 b && Nat.ble b 102 then some (b - 87)
  else if Nat.ble 65 b && Nat.ble b 70 then some (b - 55)
  else none

/-- Full chunked hex size-line parser over ASCII bytes (`1*HEXDIG`, checked `u64`). -/
def parseChunkHexAux : Nat → List Nat → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    match decodeHexByte b with
    | none => none
    | some d =>
      match chunkHexStep acc d with
      | none => none
      | some acc' => parseChunkHexAux acc' rest

def parseChunkHexBytes : List Nat → Option Nat
  | [] => none
  | b :: rest =>
    match decodeHexByte b with
    | none => none
    | some d => parseChunkHexAux d rest

/-- H04 (`hyper/src/headers.rs`, `from_digits`):
    strict RFC 9110 `1*DIGIT` decimal parser with checked `u64` arithmetic. -/
def isAsciiDigitByte (b : Nat) : Bool :=
  Nat.ble 48 b && Nat.ble b 57

def contentLengthStep (acc b : Nat) : Option Nat :=
  if isAsciiDigitByte b then
    if mulFitsBound acc 10 U64_MAX then
      let shifted := acc * 10
      let d := b - 48
      if Nat.ble d (U64_MAX - shifted) then
        some (shifted + d)
      else
        none
    else
      none
  else
    none

def parseContentLengthAux : Nat → List Nat → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    match contentLengthStep acc b with
    | none => none
    | some acc' => parseContentLengthAux acc' rest

/-- H04 full parser (`hyper/src/headers.rs::from_digits`). -/
def parseContentLengthDigits : List Nat → Option Nat
  | [] => none
  | b :: rest =>
    match contentLengthStep 0 b with
    | none => none
    | some acc => parseContentLengthAux acc rest

/-- `hyper::body::DecodedLength::checked_new` (`len <= u64::MAX - 2`). -/
def decodedLengthAccept (bs : List Nat) : Option Nat :=
  match parseContentLengthDigits bs with
  | none => none
  | some n => if Nat.ble n DECODED_LENGTH_MAX then some n else none

/-- H05 (`http/src/header/value.rs`, `is_valid_ascii` / `is_valid_ascii_or_opaque_byte`):
    uses `ConstellationCore.ByteSec.isHeaderCtl` and `isByte` to enforce RFC 9110 field-value
    validity and block CR (`0x0D`), LF (`0x0A`), NUL (`0x00`), DEL (`0x7F`), and CTL bytes. -/
def isHeaderValueByteValid (allowOpaque : Bool) (b : Nat) : Bool :=
  match allowOpaque with
  | false => (!isHeaderCtl b) && Nat.ble b 126
  | true => (!isHeaderCtl b) && isByte b

/-- H05 full byte-slice validator (`ConstellationCore.CertComb.checkAll`). -/
def headerValueBytesGate (allowOpaque : Bool) (bs : List Nat) : Bool :=
  checkAll (isHeaderValueByteValid allowOpaque) bs

/-- H06 (`hyper/src/proto/h1/role.rs`, `Server::parse` + `record_header_indices`):
    verifies initialized `MaybeUninit<HeaderIndices>` prefix `headersLen <= slotCap`,
    `nameLen < 65536` (`1 << 16`), and buffer slice bounds via `ConstellationCore.ByteSec.sliceInBounds`. -/
def h1HeaderIndicesInitGate (headersLen slotCap nameStart nameLen bufLen : Nat) : Bool :=
  Nat.ble headersLen slotCap &&
  Nat.blt nameLen H1_MAX_HEADER_NAME_BOUND &&
  sliceInBounds nameStart nameLen bufLen

/-- Pairwise header-index span validation over a parsed request header table (`PairwiseWitness`). -/
def headerSpanValid (bufLen : Nat) (span : Nat × Nat) : Bool :=
  Nat.blt span.2 H1_MAX_HEADER_NAME_BOUND && sliceInBounds span.1 span.2 bufLen

def checkHeaderSpansBatch (bufLen : Nat) (spans : List (Nat × Nat)) : Bool :=
  checkAllValid (fun cap sp => headerSpanValid cap sp) (List.replicate spans.length bufLen) spans

end HyperCodeCert.Spec.SlotAH1FramingSmuggling
