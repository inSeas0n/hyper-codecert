/-
  HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim — Universal Soundness Proofs for H07-H10
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

private theorem hcB_leOfBleTrue {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem hcB_ltOfBleFalse {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.decLe a b with
  | isFalse hnot => exact Nat.lt_of_not_ge hnot
  | isTrue hle =>
    have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
    rw [ht] at h
    exact Bool.noConfusion h

private theorem hcB_bleTrueOfLe {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

private theorem hcB_bleFalseOfLt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)

private theorem hcB_bltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  hcB_bleTrueOfLe h

private theorem hcB_bltFalseOfLe {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  hcB_bleFalseOfLt (Nat.lt_succ_of_le h)

private theorem hcB_ltOfBltTrue {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  hcB_leOfBleTrue h

/-! ### HTTP/2 9-Byte Frame Header WireJson Roundtrip & Frame Bounds -/

theorem encodeH2FrameHeader_length (h : H2FrameHeader) :
    (encodeH2FrameHeader h).length = 9 := by
  unfold encodeH2FrameHeader writeBE32
  rfl

theorem decodeH2FrameHeader_encode_roundtrip (h : H2FrameHeader)
    (hLen : h.payloadLen < H2_POW24)
    (hType : h.frameType < 256)
    (hFlags : h.flags < 256)
    (hSid : h.streamId < H2_POW31) :
    decodeH2FrameHeader (encodeH2FrameHeader h) = some h := by
  have hLenPow32 : h.payloadLen < CryptoPrim.POW32 :=
    Nat.lt_trans hLen (by decide : H2_POW24 < CryptoPrim.POW32)
  have hSidPow32 : h.streamId < CryptoPrim.POW32 :=
    Nat.lt_trans hSid (by decide : H2_POW31 < CryptoPrim.POW32)
  have hTopZero : h.payloadLen / 16777216 = 0 := Nat.div_eq_of_lt hLen
  have hSidMod : h.streamId % H2_POW31 = h.streamId := Nat.mod_eq_of_lt hSid
  have hTypeMod : h.frameType % 256 = h.frameType := Nat.mod_eq_of_lt hType
  have hFlagsMod : h.flags % 256 = h.flags := Nat.mod_eq_of_lt hFlags
  have hLenRT : readBE32 (writeBE32 h.payloadLen) = some h.payloadLen :=
    readBE32_writeBE32_roundtrip h.payloadLen hLenPow32
  have hSidRT : readBE32 (writeBE32 h.streamId) = some h.streamId :=
    readBE32_writeBE32_roundtrip h.streamId hSidPow32
  unfold encodeH2FrameHeader
  rw [hSidMod, hTypeMod, hFlagsMod]
  unfold writeBE32 at hLenRT hSidRT ⊢
  rw [hTopZero] at hLenRT
  dsimp only [decodeH2FrameHeader, List.cons_append, List.nil_append]
  rw [hLenRT, hSidRT]
  dsimp only
  rw [hSidMod]

theorem h2FrameSizeValid_sound (declared actual maxFrame : Nat)
    (h : h2FrameSizeValid declared actual maxFrame = true) :
    actual ≤ declared ∧ declared ≤ maxFrame ∧ actual ≤ maxFrame :=
  frameBoundOk_sound declared actual maxFrame h

/-! ### H07: `GHSA-q83h-524g-xf6h` — Bounded Empty Non-Final `DATA` Frames -/

theorem h2EmptyDataGate_safe : H2EmptyDataGateSafe h2EmptyDataGate := by
  intro chargedCount maxEmpty
  exact ⟨fun hlt => hcB_bleFalseOfLt hlt, fun hle => hcB_bleTrueOfLe hle⟩

theorem h2EmptyDataCleanSys_safe (maxEmpty : Nat) :
    ∀ s, Reachable (h2EmptyDataCleanSys maxEmpty) s → h2EmptyDataSafeInv s := by
  apply inv_holds_all_reachable (h2EmptyDataCleanSys maxEmpty) h2EmptyDataSafeInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨Nat.zero_le maxEmpty, rfl⟩
  · intro s s' hInv hStep
    rcases hInv with ⟨hLe, hBreach⟩
    cases hStep with
    | recvNonEmptyData _ => exact ⟨hLe, hBreach⟩
    | recvEmptyUsingAllowance _ _ => exact ⟨hLe, hBreach⟩
    | recvEmptyCharged _ _ =>
      cases hok : h2EmptyDataGate (s.chargedEmpty + 1) s.maxEmpty with
      | false =>
        dsimp only [h2EmptyDataSafeInv, H2EmptyDataFloodInvariant]
        rw [hBreach]
        exact ⟨hLe, rfl⟩
      | true =>
        have hNextLe : s.chargedEmpty + 1 ≤ s.maxEmpty := hcB_leOfBleTrue hok
        have hNoLt : Nat.blt s.maxEmpty (s.chargedEmpty + 1) = false := hcB_bltFalseOfLe hNextLe
        dsimp only [h2EmptyDataSafeInv, H2EmptyDataFloodInvariant]
        rw [hNoLt, hBreach]
        exact ⟨hNextLe, rfl⟩

/-! ### H08: `GHSA-q6cp-qfwq-4gcv` — Bounded `CONTINUATION` Frame Flood Ceiling -/

theorem calcMaxContinuationFrames_ge_five (headerMax frameMax : Nat) :
    5 ≤ calcMaxContinuationFrames headerMax frameMax := by
  unfold calcMaxContinuationFrames
  dsimp only
  cases hlt : Nat.blt
      ((if Nat.blt (if frameMax == 0 then 1 else headerMax / frameMax) 1 then 1
        else if frameMax == 0 then 1 else headerMax / frameMax) +
       (if Nat.blt (if frameMax == 0 then 1 else headerMax / frameMax) 1 then 1
        else if frameMax == 0 then 1 else headerMax / frameMax) / 4) 5 with
  | true => exact Nat.le_refl 5
  | false =>
    exact Nat.le_of_lt_succ (hcB_ltOfBleFalse hlt)

theorem h2ContinuationFloodGate_safe : H2ContinuationFloodSafe h2ContinuationFloodGate := by
  intro isEndHeaders curCount maxCont
  cases isEndHeaders with
  | true => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | false =>
    exact ⟨fun h => Bool.noConfusion h,
           fun _ hlt => hcB_bleFalseOfLt hlt,
           fun _ hle => hcB_bleTrueOfLe hle⟩

theorem h2ContinuationCleanSys_safe (maxCont : Nat) :
    ∀ s, Reachable (h2ContinuationCleanSys maxCont) s → h2ContinuationSafeInv s := by
  apply inv_holds_all_reachable (h2ContinuationCleanSys maxCont) h2ContinuationSafeInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨Nat.zero_le maxCont, rfl⟩
  · intro s s' hInv hStep
    rcases hInv with ⟨hLe, hBreach⟩
    cases hStep with
    | recvContinuation isEnd _ _ =>
      cases isEnd with
      | true =>
        dsimp only [h2ContinuationSafeInv, H2ContinuationInvariant, h2ContinuationFloodGate]
        rw [hBreach]
        exact ⟨Nat.zero_le s.maxCont, rfl⟩
      | false =>
        cases hok : h2ContinuationFloodGate false s.contCount s.maxCont with
        | false =>
          dsimp only [h2ContinuationSafeInv, H2ContinuationInvariant]
          rw [hBreach]
          exact ⟨hLe, rfl⟩
        | true =>
          have hNextLe : s.contCount + 1 ≤ s.maxCont := hcB_leOfBleTrue hok
          have hNoLt : Nat.blt s.maxCont (s.contCount + 1) = false := hcB_bltFalseOfLe hNextLe
          dsimp only [h2ContinuationSafeInv, H2ContinuationInvariant]
          rw [hNoLt, hBreach]
          exact ⟨hNextLe, rfl⟩

/-! ### H09: `GHSA-8r5v-vm4m-4g25` — Bounded Local Protocol-Error `RST_STREAM` Budget -/

theorem h2LocalErrorResetGate_safe : H2LocalErrorResetCapSafe h2LocalErrorResetGate := by
  intro curResets maxResets
  exact ⟨fun hge => hcB_bltFalseOfLe hge, fun hlt => hcB_bltTrueOfLt hlt⟩

theorem h2ResetBudgetCleanSys_safe (maxResets : Nat) :
    ∀ s, Reachable (h2ResetBudgetCleanSys maxResets) s → h2ResetBudgetSafeInv s := by
  apply inv_holds_all_reachable (h2ResetBudgetCleanSys maxResets) h2ResetBudgetSafeInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨Nat.zero_le maxResets, rfl⟩
  · intro s s' hInv hStep
    rcases hInv with ⟨hLe, hBreach⟩
    cases hStep with
    | triggerLocalErrorReset _ =>
      cases hok : h2LocalErrorResetGate s.localErrorResets s.maxLocalErrorResets with
      | false =>
        dsimp only [h2ResetBudgetSafeInv, H2ResetBudgetInvariant]
        rw [hBreach]
        exact ⟨hLe, rfl⟩
      | true =>
        have hLt : s.localErrorResets < s.maxLocalErrorResets := hcB_ltOfBltTrue hok
        have hNextLe : s.localErrorResets + 1 ≤ s.maxLocalErrorResets := Nat.succ_le_of_lt hLt
        have hNoGe : Nat.ble s.maxLocalErrorResets s.localErrorResets = false := hcB_bleFalseOfLt hLt
        dsimp only [h2ResetBudgetSafeInv, H2ResetBudgetInvariant]
        rw [hNoGe, hBreach]
        exact ⟨hNextLe, rfl⟩

/-! ### H10: `CVE-2023-26964` — Pending-Accept Reset Cap & Stream Reclamation Conservation -/

theorem h2RemotePendingResetGate_safe : H2RemotePendingResetSafe h2RemotePendingResetGate := by
  intro isPending curRemote maxRemote
  cases isPending with
  | false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => rfl⟩
  | true =>
    exact ⟨fun _ hge => hcB_bltFalseOfLe hge,
           fun _ hlt => hcB_bltTrueOfLt hlt,
           fun h => Bool.noConfusion h⟩

theorem h2StreamReclaimCleanSys_safe (maxConcurrent maxPendingResets : Nat) :
    ∀ s, Reachable (h2StreamReclaimCleanSys maxConcurrent maxPendingResets) s →
      h2StreamReclaimSafeInv s := by
  apply inv_holds_all_reachable (h2StreamReclaimCleanSys maxConcurrent maxPendingResets) h2StreamReclaimSafeInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨Nat.zero_le maxConcurrent, Nat.zero_le maxPendingResets,
           Nat.zero_le (maxConcurrent + maxPendingResets), rfl⟩
  · intro s s' hInv hStep
    rcases hInv with ⟨hAct, hPend, hSum, hBreach⟩
    cases hStep with
    | openStream _ hCap =>
      have hAct' : s.activeStreams + 1 ≤ s.maxConcurrent := Nat.succ_le_of_lt hCap
      exact ⟨hAct', hPend, Nat.add_le_add hAct' hPend, hBreach⟩
    | remoteResetPending _ _ =>
      cases hok : h2RemotePendingResetGate true s.pendingRemoteResets s.maxPendingResets with
      | false =>
        dsimp only [h2StreamReclaimSafeInv, H2StreamReclaimInvariant]
        rw [hBreach]
        exact ⟨hAct, hPend, hSum, rfl⟩
      | true =>
        have hLt : s.pendingRemoteResets < s.maxPendingResets := hcB_ltOfBltTrue hok
        have hPend' : s.pendingRemoteResets + 1 ≤ s.maxPendingResets := Nat.succ_le_of_lt hLt
        have hAct' : s.activeStreams - 1 ≤ s.maxConcurrent :=
          Nat.le_trans (Nat.sub_le s.activeStreams 1) hAct
        have hNoGe : Nat.ble s.maxPendingResets s.pendingRemoteResets = false := hcB_bleFalseOfLt hLt
        dsimp only [h2StreamReclaimSafeInv, H2StreamReclaimInvariant]
        rw [hNoGe, hBreach]
        exact ⟨hAct', hPend', Nat.add_le_add hAct' hPend', rfl⟩
    | reapAcceptedReset _ _ =>
      have hPend' : s.pendingRemoteResets - 1 ≤ s.maxPendingResets :=
        Nat.le_trans (Nat.sub_le s.pendingRemoteResets 1) hPend
      exact ⟨hAct, hPend', Nat.add_le_add hAct hPend', hBreach⟩

theorem h2StreamIdsStrictlyIncreasing_sound (ids : List Nat)
    (h : h2StreamIdsStrictlyIncreasing ids = true) :
    ∀ i j (hi : i < ids.length) (hj : j < ids.length), i < j → ids[i] < ids[j] := by
  intro i j hi hj hij
  have hpair := checkAllNatPairs_sound (fun a b => Nat.blt a b) ids h i j hi hj hij
  exact hcB_ltOfBltTrue hpair

end HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim
