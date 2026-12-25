/-
  HyperCodeCert.Spec.SlotBH2FrameFloodReclaim — Tier-2 Executable Models for H07-H10
  Target: hyperium/h2 v0.4.21 (src/proto/streams/{counts,recv,streams}.rs, src/codec/framed_read.rs,
          src/frame/head.rs, src/proto/mod.rs)
  Consumes ConstellationCore v1.5.0: Protocol, WireJson, ByteSec, CertComb, PairwiseWitness.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec

/-- `h2::proto::MAX_RECV_EMPTY_DATA_FRAMES` (`src/proto/mod.rs:40`). -/
def H2_MAX_RECV_EMPTY_DATA_FRAMES : Nat := 100

/-- `h2::proto::DEFAULT_REMOTE_RESET_STREAM_MAX` (`src/proto/mod.rs:34`). -/
def H2_DEFAULT_REMOTE_RESET_MAX : Nat := 20

/-- `h2::proto::DEFAULT_LOCAL_RESET_COUNT_MAX` (`src/proto/mod.rs:35`). -/
def H2_DEFAULT_LOCAL_RESET_MAX : Nat := 1024

/-- `h2::frame::DEFAULT_MAX_FRAME_SIZE` (`16384`) and `MAX_MAX_FRAME_SIZE` (`16777215`). -/
def H2_DEFAULT_MAX_FRAME_SIZE : Nat := 16384
def H2_MAX_FRAME_SIZE : Nat := 16777215
def H2_POW24 : Nat := 16777216
def H2_POW31 : Nat := 2147483648

/-- HTTP/2 9-byte frame header (`RFC 9113 §4.1`, `h2/src/frame/head.rs`). -/
structure H2FrameHeader where
  payloadLen : Nat
  frameType : Nat
  flags : Nat
  streamId : Nat
  deriving Repr, DecidableEq

/-- Encode HTTP/2 9-byte frame header using `ConstellationCore.WireJson.writeBE32`
    (lower 3 bytes for 24-bit length, 1 byte type, 1 byte flags, 4-byte BE31 stream ID).
    Uses exhaustive 2-branch list matching (0 wildcard fallbacks, 0 `Classical.choice`). -/
def encodeH2FrameHeader (h : H2FrameHeader) : List Nat :=
  let sidBytes := writeBE32 (h.streamId % H2_POW31)
  match writeBE32 h.payloadLen with
  | [] => []
  | _ :: rest => rest ++ [h.frameType % 256, h.flags % 256] ++ sidBytes

/-- Decode HTTP/2 9-byte frame header using `ConstellationCore.WireJson.readBE32`
    with exhaustive 2-branch nested matching (0 `Classical.choice`). -/
def decodeH2FrameHeader (bs : List Nat) : Option H2FrameHeader :=
  match bs with
  | [] => none
  | l0 :: r1 => match r1 with
    | [] => none
    | l1 :: r2 => match r2 with
      | [] => none
      | l2 :: r3 => match r3 with
        | [] => none
        | ty :: r4 => match r4 with
          | [] => none
          | fl :: r5 => match r5 with
            | [] => none
            | s0 :: r6 => match r6 with
              | [] => none
              | s1 :: r7 => match r7 with
                | [] => none
                | s2 :: r8 => match r8 with
                  | [] => none
                  | s3 :: r9 => match r9 with
                    | _ :: _ => none
                    | [] =>
                      match readBE32 [0, l0, l1, l2] with
                      | none => none
                      | some plen =>
                        match readBE32 [s0, s1, s2, s3] with
                        | none => none
                        | some rawSid =>
                          some {
                            payloadLen := plen
                            frameType := ty
                            flags := fl
                            streamId := rawSid % H2_POW31
                          }

/-- Check HTTP/2 frame payload bound via `ConstellationCore.ByteSec.frameBoundOk`. -/
def h2FrameSizeValid (declared actual maxFrame : Nat) : Bool :=
  frameBoundOk declared actual maxFrame

/-! ### H07: `GHSA-q83h-524g-xf6h` — Bounded Empty Non-Final `DATA` Frames -/

/-- H07 gate (`h2/src/proto/streams/counts.rs::record_data_frame`). -/
def h2EmptyDataGate (chargedCount maxEmpty : Nat) : Bool :=
  Nat.ble chargedCount maxEmpty

/-- Operational state of an HTTP/2 connection receiving empty/non-empty `DATA` frames. -/
structure H2EmptyDataState where
  chargedEmpty : Nat
  maxEmpty : Nat
  streamAllowsOneEmpty : Bool
  goAwaySent : Bool
  floodBreached : Bool
  deriving Repr, DecidableEq

def h2EmptyDataInit (maxEmpty : Nat) : H2EmptyDataState :=
  {
    chargedEmpty := 0
    maxEmpty := maxEmpty
    streamAllowsOneEmpty := true
    goAwaySent := false
    floodBreached := false
  }

/-- Operational step for HTTP/2 `DATA` frame accounting (`recv.rs:786` + `counts.rs:121`).
    `gate` receives `(nextCharged, maxEmpty)`; violation observer `floodBreached` is symmetric. -/
inductive H2EmptyDataStep (gate : Nat → Nat → Bool) :
    H2EmptyDataState → H2EmptyDataState → Prop where
  | recvNonEmptyData (s : H2EmptyDataState) (hOpen : s.goAwaySent = false) :
      H2EmptyDataStep gate s { s with streamAllowsOneEmpty := true }
  | recvEmptyUsingAllowance (s : H2EmptyDataState)
      (hOpen : s.goAwaySent = false)
      (hAllow : s.streamAllowsOneEmpty = true) :
      H2EmptyDataStep gate s { s with streamAllowsOneEmpty := false }
  | recvEmptyCharged (s : H2EmptyDataState)
      (hOpen : s.goAwaySent = false)
      (hNoAllow : s.streamAllowsOneEmpty = false) :
      H2EmptyDataStep gate s {
        chargedEmpty := if gate (s.chargedEmpty + 1) s.maxEmpty then s.chargedEmpty + 1 else s.chargedEmpty
        maxEmpty := s.maxEmpty
        streamAllowsOneEmpty := false
        goAwaySent := !(gate (s.chargedEmpty + 1) s.maxEmpty)
        floodBreached := s.floodBreached || (gate (s.chargedEmpty + 1) s.maxEmpty && Nat.blt s.maxEmpty (s.chargedEmpty + 1))
      }

def h2EmptyDataCleanSys (maxEmpty : Nat) : TransSys H2EmptyDataState :=
  { init := fun s => s = h2EmptyDataInit maxEmpty, step := H2EmptyDataStep h2EmptyDataGate }

def h2EmptyDataSafeInv (s : H2EmptyDataState) : Prop :=
  H2EmptyDataFloodInvariant s.chargedEmpty s.maxEmpty s.floodBreached

/-- Simulate `n` consecutive empty non-EOS DATA frames on a single stream with initial
    1-frame allowance (`h2 v0.4.21`: 1st frame uses allowance, next `n - 1` frames are charged). -/
def h2EmptyDataBatchAccept (numEmptyFrames maxEmpty : Nat) (sendNonEmptyBetween : Bool) : Bool :=
  match sendNonEmptyBetween with
  | true => true
  | false =>
    match numEmptyFrames with
    | 0 => true
    | k + 1 => h2EmptyDataGate k maxEmpty

/-! ### H08: `GHSA-q6cp-qfwq-4gcv` — Bounded `CONTINUATION` Frame Flood Ceiling -/

/-- Exact Pure-`Init` model of `h2/src/codec/framed_read.rs::calc_max_continuation_frames`. -/
def calcMaxContinuationFrames (headerMax frameMax : Nat) : Nat :=
  let rawMin := if frameMax == 0 then 1 else headerMax / frameMax
  let minFrames := if Nat.blt rawMin 1 then 1 else rawMin
  let padding := minFrames / 4
  let total := minFrames + padding
  if Nat.blt total 5 then 5 else total

/-- H08 gate (`h2/src/codec/framed_read.rs::decode_frame` `Kind::Continuation`). -/
def h2ContinuationFloodGate (isEndHeaders : Bool) (curCount maxCont : Nat) : Bool :=
  match isEndHeaders with
  | true => true
  | false => Nat.ble (curCount + 1) maxCont

structure H2ContinuationState where
  contCount : Nat
  maxCont : Nat
  inPartialBlock : Bool
  goAwaySent : Bool
  floodBreached : Bool
  deriving Repr, DecidableEq

def h2ContinuationInit (maxCont : Nat) : H2ContinuationState :=
  {
    contCount := 0
    maxCont := maxCont
    inPartialBlock := true
    goAwaySent := false
    floodBreached := false
  }

inductive H2ContinuationStep (gate : Bool → Nat → Nat → Bool) :
    H2ContinuationState → H2ContinuationState → Prop where
  | recvContinuation (s : H2ContinuationState) (isEndHeaders : Bool)
      (hOpen : s.goAwaySent = false) (hPartial : s.inPartialBlock = true) :
      H2ContinuationStep gate s {
        contCount := if gate isEndHeaders s.contCount s.maxCont then (if isEndHeaders then 0 else s.contCount + 1) else s.contCount
        maxCont := s.maxCont
        inPartialBlock := if gate isEndHeaders s.contCount s.maxCont then !isEndHeaders else false
        goAwaySent := !(gate isEndHeaders s.contCount s.maxCont)
        floodBreached := s.floodBreached || (gate isEndHeaders s.contCount s.maxCont && !isEndHeaders && Nat.blt s.maxCont (s.contCount + 1))
      }

def h2ContinuationCleanSys (maxCont : Nat) : TransSys H2ContinuationState :=
  { init := fun s => s = h2ContinuationInit maxCont, step := H2ContinuationStep h2ContinuationFloodGate }

def h2ContinuationSafeInv (s : H2ContinuationState) : Prop :=
  H2ContinuationInvariant s.contCount s.maxCont s.floodBreached

/-- Simulate `n` non-final `CONTINUATION` frames followed by optional `END_HEADERS`. -/
def h2ContinuationBatchAccept (numNonFinalCont : Nat) (headerMax frameMax : Nat) : Bool :=
  let maxC := calcMaxContinuationFrames headerMax frameMax
  Nat.ble numNonFinalCont maxC

/-! ### H09: `GHSA-8r5v-vm4m-4g25` — Bounded Library-Generated Error `RST_STREAM` Budget -/

/-- H09 gate (`h2/src/proto/streams/counts.rs::can_inc_num_local_error_resets`). -/
def h2LocalErrorResetGate (curResets maxResets : Nat) : Bool :=
  Nat.blt curResets maxResets

structure H2ResetBudgetState where
  localErrorResets : Nat
  maxLocalErrorResets : Nat
  goAwaySent : Bool
  budgetBreached : Bool
  deriving Repr, DecidableEq

def h2ResetBudgetInit (maxResets : Nat) : H2ResetBudgetState :=
  {
    localErrorResets := 0
    maxLocalErrorResets := maxResets
    goAwaySent := false
    budgetBreached := false
  }

inductive H2ResetBudgetStep (gate : Nat → Nat → Bool) :
    H2ResetBudgetState → H2ResetBudgetState → Prop where
  | triggerLocalErrorReset (s : H2ResetBudgetState) (hOpen : s.goAwaySent = false) :
      H2ResetBudgetStep gate s {
        localErrorResets := if gate s.localErrorResets s.maxLocalErrorResets then s.localErrorResets + 1 else s.localErrorResets
        maxLocalErrorResets := s.maxLocalErrorResets
        goAwaySent := !(gate s.localErrorResets s.maxLocalErrorResets)
        budgetBreached := s.budgetBreached || (gate s.localErrorResets s.maxLocalErrorResets && Nat.ble s.maxLocalErrorResets s.localErrorResets)
      }

def h2ResetBudgetCleanSys (maxResets : Nat) : TransSys H2ResetBudgetState :=
  { init := fun s => s = h2ResetBudgetInit maxResets, step := H2ResetBudgetStep h2LocalErrorResetGate }

def h2ResetBudgetSafeInv (s : H2ResetBudgetState) : Prop :=
  H2ResetBudgetInvariant s.localErrorResets s.maxLocalErrorResets s.budgetBreached

/-! ### H10: `CVE-2023-26964` — Pending-Accept Reset Cap & Stream Reclamation Conservation -/

/-- H10 gate (`h2/src/proto/streams/recv.rs::recv_reset` + `counts.rs::can_inc_num_remote_reset_streams`). -/
def h2RemotePendingResetGate (isPendingAccept : Bool) (curRemoteResets maxRemoteResets : Nat) : Bool :=
  match isPendingAccept with
  | false => true
  | true => Nat.blt curRemoteResets maxRemoteResets

structure H2StreamReclaimState where
  activeStreams : Nat
  maxConcurrent : Nat
  pendingRemoteResets : Nat
  maxPendingResets : Nat
  goAwaySent : Bool
  reclaimBreached : Bool
  deriving Repr, DecidableEq

def h2StreamReclaimInit (maxConcurrent maxPendingResets : Nat) : H2StreamReclaimState :=
  {
    activeStreams := 0
    maxConcurrent := maxConcurrent
    pendingRemoteResets := 0
    maxPendingResets := maxPendingResets
    goAwaySent := false
    reclaimBreached := false
  }

inductive H2StreamReclaimStep (gate : Bool → Nat → Nat → Bool) :
    H2StreamReclaimState → H2StreamReclaimState → Prop where
  | openStream (s : H2StreamReclaimState)
      (hOpen : s.goAwaySent = false)
      (hCap : s.activeStreams < s.maxConcurrent) :
      H2StreamReclaimStep gate s { s with activeStreams := s.activeStreams + 1 }
  | remoteResetPending (s : H2StreamReclaimState)
      (hOpen : s.goAwaySent = false)
      (hActive : 0 < s.activeStreams) :
      H2StreamReclaimStep gate s {
        activeStreams := if gate true s.pendingRemoteResets s.maxPendingResets then s.activeStreams - 1 else s.activeStreams
        maxConcurrent := s.maxConcurrent
        pendingRemoteResets := if gate true s.pendingRemoteResets s.maxPendingResets then s.pendingRemoteResets + 1 else s.pendingRemoteResets
        maxPendingResets := s.maxPendingResets
        goAwaySent := !(gate true s.pendingRemoteResets s.maxPendingResets)
        reclaimBreached := s.reclaimBreached || (gate true s.pendingRemoteResets s.maxPendingResets && Nat.ble s.maxPendingResets s.pendingRemoteResets)
      }
  | reapAcceptedReset (s : H2StreamReclaimState)
      (hOpen : s.goAwaySent = false)
      (hPend : 0 < s.pendingRemoteResets) :
      H2StreamReclaimStep gate s { s with pendingRemoteResets := s.pendingRemoteResets - 1 }

def h2StreamReclaimCleanSys (maxConcurrent maxPendingResets : Nat) : TransSys H2StreamReclaimState :=
  {
    init := fun s => s = h2StreamReclaimInit maxConcurrent maxPendingResets
    step := H2StreamReclaimStep h2RemotePendingResetGate
  }

def h2StreamReclaimSafeInv (s : H2StreamReclaimState) : Prop :=
  H2StreamReclaimInvariant s.activeStreams s.maxConcurrent s.pendingRemoteResets s.maxPendingResets s.reclaimBreached

/-- Pairwise distinct stream-ID monotonicity validator using `ConstellationCore.PairwiseWitness`. -/
def h2StreamIdsStrictlyIncreasing (ids : List Nat) : Bool :=
  checkAllNatPairs (fun a b => Nat.blt a b) ids

end HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
