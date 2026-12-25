/-
  HyperCodeCert.Spec.SlotCHttpHeaderMapSafety — Tier-2 Executable Models for H11-H12
  Target: hyperium/http v1.6.0 (src/header/map.rs)
  Consumes ConstellationCore v1.5.0: MemLayout, Protocol, CertComb, PairwiseWitness.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

open ConstellationCore
open ConstellationCore.MemLayout
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec

/-- Maximum usable capacity of `http::HeaderMap` (`usable_capacity(32768) = 24576`). -/
def HEADERMAP_MAX_USABLE : Nat := 24576

/-- Exact model of `http/src/header/map.rs::usable_capacity`. -/
def usableCapacity (cap : Nat) : Nat :=
  cap - cap / 4

/-- Exact model of `http/src/header/map.rs::to_raw_capacity` with overflow guard against `wordBound`. -/
def toRawCapacityChecked (n wordBound : Nat) : Option Nat :=
  let third := n / 3
  if Nat.ble third (wordBound - n) && Nat.ble n wordBound then
    some (n + third)
  else
    none

/-- Exact bounded power-of-two ceiling `<= HEADERMAP_MAX_SIZE (32768)`.
    Every `some r` branch satisfies `ConstellationCore.MemLayout.isPow2Nat r = true`. -/
def nextPow2HeaderMap (n : Nat) : Option Nat :=
  if Nat.ble n 1 then some 1
  else if Nat.ble n 2 then some 2
  else if Nat.ble n 4 then some 4
  else if Nat.ble n 8 then some 8
  else if Nat.ble n 16 then some 16
  else if Nat.ble n 32 then some 32
  else if Nat.ble n 64 then some 64
  else if Nat.ble n 128 then some 128
  else if Nat.ble n 256 then some 256
  else if Nat.ble n 512 then some 512
  else if Nat.ble n 1024 then some 1024
  else if Nat.ble n 2048 then some 2048
  else if Nat.ble n 4096 then some 4096
  else if Nat.ble n 8192 then some 8192
  else if Nat.ble n 16384 then some 16384
  else if Nat.ble n 32768 then some 32768
  else none

/-- H11 (`http/src/header/map.rs`, `HeaderMap::try_reserve` & `try_with_capacity`):
    computes checked `cap = curLen + additional`, `raw = to_raw_capacity(cap)`,
    and bounded power-of-two `<= HEADERMAP_MAX_SIZE = 32768`. -/
def headerMapTryReserve (curLen additional wordBound : Nat) : Option Nat :=
  if Nat.ble curLen wordBound && Nat.ble additional (wordBound - curLen) then
    let total := curLen + additional
    if total == 0 then
      some 0
    else
      match toRawCapacityChecked total wordBound with
      | none => none
      | some rawCap => nextPow2HeaderMap rawCap
  else
    none

/-- H12a (`http/src/header/map.rs`, `HeaderMap::drain`):
    checks that `entries.len` was zeroed immediately upon creating `Drain`, ensuring zero
    elements are ever dropped by `HeaderMap::drop` after being moved out via `Drain::next`. -/
def headerMapDrainLinearGate (postDrainEntriesLen movedCount droppedByMapCount : Nat) : Bool :=
  match postDrainEntriesLen with
  | 0 =>
    match droppedByMapCount with
    | 0 => true
    | _ + 1 =>
      match movedCount with
      | 0 => true
      | _ + 1 => false
  | _ + 1 => false

/-- Operational linear-ownership state machine for `HeaderMap::drain` (`CVE-2019-25009`). -/
structure HeaderMapDrainState where
  initialLen : Nat
  mapEntriesLen : Nat
  drainIdx : Nat
  drainActive : Bool
  drainForgotten : Bool
  mapDropped : Bool
  doubleDropped : Bool
  deriving Repr, DecidableEq

def headerMapDrainInit (n : Nat) : HeaderMapDrainState :=
  {
    initialLen := n
    mapEntriesLen := n
    drainIdx := 0
    drainActive := false
    drainForgotten := false
    mapDropped := false
    doubleDropped := false
  }

/-- Operational `HeaderMap::drain` lifecycle steps parameterized by `zeroEntriesUpfront`.
    - Clean (`zeroEntriesUpfront = true`): `beginDrain` sets `mapEntriesLen := 0` immediately.
    - Reverted (`zeroEntriesUpfront = false`): `beginDrain` leaves `mapEntriesLen := s.initialLen`
      and defers `mapEntriesLen := 0` until `dropDrain`, so `forgetDrain` followed by `dropMap`
      triggers a double-drop whenever `0 < s.drainIdx` and `0 < s.mapEntriesLen`!
    The violation observer `doubleDropped` is IDENTICAL across clean and reverted systems. -/
inductive HeaderMapDrainStep (zeroEntriesUpfront : Bool) :
    HeaderMapDrainState → HeaderMapDrainState → Prop where
  | beginDrain (s : HeaderMapDrainState)
      (hNotActive : s.drainActive = false)
      (hNotForgotten : s.drainForgotten = false)
      (hNotDropped : s.mapDropped = false) :
      HeaderMapDrainStep zeroEntriesUpfront s {
        s with
        mapEntriesLen := if zeroEntriesUpfront then 0 else s.mapEntriesLen
        drainActive := true
      }
  | drainNext (s : HeaderMapDrainState)
      (hActive : s.drainActive = true)
      (hRem : s.drainIdx < s.initialLen) :
      HeaderMapDrainStep zeroEntriesUpfront s {
        s with
        drainIdx := s.drainIdx + 1
      }
  | dropDrain (s : HeaderMapDrainState)
      (hActive : s.drainActive = true) :
      HeaderMapDrainStep zeroEntriesUpfront s {
        s with
        mapEntriesLen := 0
        drainIdx := s.initialLen
        drainActive := false
      }
  | forgetDrain (s : HeaderMapDrainState)
      (hActive : s.drainActive = true) :
      HeaderMapDrainStep zeroEntriesUpfront s {
        s with
        drainActive := false
        drainForgotten := true
      }
  | dropMap (s : HeaderMapDrainState)
      (hNotActive : s.drainActive = false)
      (hNotDropped : s.mapDropped = false) :
      HeaderMapDrainStep zeroEntriesUpfront s {
        s with
        mapEntriesLen := 0
        mapDropped := true
        doubleDropped := s.doubleDropped || (Nat.blt 0 s.drainIdx && Nat.blt 0 s.mapEntriesLen)
      }

def headerMapDrainCleanSys (n : Nat) : TransSys HeaderMapDrainState :=
  { init := fun s => s = headerMapDrainInit n, step := HeaderMapDrainStep true }

/-- Strengthened inductive invariant for `HeaderMapDrainCleanSys`: whenever `drainIdx > 0`
    (any element has been moved out), `mapEntriesLen` is already `0`. -/
def headerMapDrainIndInv (s : HeaderMapDrainState) : Prop :=
  HeaderMapDrainInvariant s.doubleDropped ∧
  (s.drainActive = true → s.mapEntriesLen = 0) ∧
  (0 < s.drainIdx → s.mapEntriesLen = 0)

/-- Pairwise disjointness validator over drained slot indices (`PairwiseWitness` + `MemLayout`). -/
def drainedSlotsDistinct (slots : List Nat) : Bool :=
  checkAllNatPairs (fun i j => !decide (i = j)) slots

/-- Compute expected total drops for `(initialLen, consumedCount, forgetDrain)` on clean `HeaderMap::drain`. -/
def cleanDrainTotalDrops (initialLen consumedCount : Nat) (forgetDrain : Bool) : Nat :=
  let moved := if Nat.ble consumedCount initialLen then consumedCount else initialLen
  match forgetDrain with
  | true => moved
  | false => initialLen

end HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
