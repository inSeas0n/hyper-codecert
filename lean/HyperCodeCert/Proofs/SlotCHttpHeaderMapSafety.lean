/-
  HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety — Universal Soundness Proofs for H11-H12
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

open ConstellationCore
open ConstellationCore.MemLayout
open ConstellationCore.Protocol
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

private theorem hcC_leOfBleTrue {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem hcC_bleFalseOfLt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)

private theorem hcC_ltOfBltTrue {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem hcC_notEqTrueIffFalse {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

/-! ### H11: `CVE-2020-25574` (`GHSA-x7vr-c387-8w57`) — `HeaderMap::try_reserve` Capacity Safety -/

/-- Exact constructive bound: for any `n` and `m`, if `n + n / 3 ≤ 4 * m`, then `n ≤ 3 * m`. -/
private theorem hcC_le_three_mul_of_raw_le_four_mul {n m : Nat}
    (h : n + n / 3 ≤ 4 * m) : n ≤ 3 * m := by
  cases Nat.decLe n (3 * m) with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hge1 : 3 * m + 1 ≤ n := Nat.lt_of_not_ge hgt
    have hge3m : 3 * m ≤ n := Nat.le_trans (Nat.le_succ (3 * m)) hge1
    have hdiv : m ≤ n / 3 := by
      have h1 : (3 * m) / 3 ≤ n / 3 := Nat.div_le_div_right hge3m
      rw [Nat.mul_comm 3 m, Nat.mul_div_cancel m (Nat.succ_pos 2)] at h1
      exact h1
    have hsum : (3 * m + 1) + m ≤ n + n / 3 := Nat.add_le_add hge1 hdiv
    have h4m : 4 * m + 1 = (3 * m + 1) + m := by
      rw [Nat.add_right_comm, Nat.succ_mul 3 m]
    rw [← h4m] at hsum
    exact False.elim (Nat.not_lt_of_ge h hsum)

/-- Usable capacity theorem: for every power-of-two `r` in `{1, 2, 4, ..., 32768}`,
    if `n + n / 3 ≤ r`, then `n ≤ usableCapacity r = r - r / 4`. -/
private theorem nextPow2HeaderMap_props (x r : Nat) (h : nextPow2HeaderMap x = some r) :
    x ≤ r ∧ r ≤ HEADERMAP_MAX_SIZE ∧ isPow2Nat r = true ∧
    (∀ n, x = n + n / 3 → n ≤ r - r / 4) := by
  unfold nextPow2HeaderMap at h
  cases h1 : Nat.ble x 1 <;> rw [h1] at h
  · cases h2 : Nat.ble x 2 <;> rw [h2] at h
    · cases h4 : Nat.ble x 4 <;> rw [h4] at h
      · cases h8 : Nat.ble x 8 <;> rw [h8] at h
        · cases h16 : Nat.ble x 16 <;> rw [h16] at h
          · cases h32 : Nat.ble x 32 <;> rw [h32] at h
            · cases h64 : Nat.ble x 64 <;> rw [h64] at h
              · cases h128 : Nat.ble x 128 <;> rw [h128] at h
                · cases h256 : Nat.ble x 256 <;> rw [h256] at h
                  · cases h512 : Nat.ble x 512 <;> rw [h512] at h
                    · cases h1024 : Nat.ble x 1024 <;> rw [h1024] at h
                      · cases h2048 : Nat.ble x 2048 <;> rw [h2048] at h
                        · cases h4096 : Nat.ble x 4096 <;> rw [h4096] at h
                          · cases h8192 : Nat.ble x 8192 <;> rw [h8192] at h
                            · cases h16384 : Nat.ble x 16384 <;> rw [h16384] at h
                              · cases h32768 : Nat.ble x 32768 <;> rw [h32768] at h
                                · exact nomatch h
                                · cases h
                                  have hle := hcC_leOfBleTrue h32768
                                  exact ⟨hle, Nat.le_refl 32768, rfl, fun n hn => by
                                    rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 8192) hle⟩
                              · cases h
                                have hle := hcC_leOfBleTrue h16384
                                exact ⟨hle, by decide, rfl, fun n hn => by
                                  rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 4096) hle⟩
                            · cases h
                              have hle := hcC_leOfBleTrue h8192
                              exact ⟨hle, by decide, rfl, fun n hn => by
                                rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 2048) hle⟩
                          · cases h
                            have hle := hcC_leOfBleTrue h4096
                            exact ⟨hle, by decide, rfl, fun n hn => by
                              rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 1024) hle⟩
                        · cases h
                          have hle := hcC_leOfBleTrue h2048
                          exact ⟨hle, by decide, rfl, fun n hn => by
                            rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 512) hle⟩
                      · cases h
                        have hle := hcC_leOfBleTrue h1024
                        exact ⟨hle, by decide, rfl, fun n hn => by
                          rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 256) hle⟩
                    · cases h
                      have hle := hcC_leOfBleTrue h512
                      exact ⟨hle, by decide, rfl, fun n hn => by
                        rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 128) hle⟩
                  · cases h
                    have hle := hcC_leOfBleTrue h256
                    exact ⟨hle, by decide, rfl, fun n hn => by
                      rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 64) hle⟩
                · cases h
                  have hle := hcC_leOfBleTrue h128
                  exact ⟨hle, by decide, rfl, fun n hn => by
                    rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 32) hle⟩
              · cases h
                have hle := hcC_leOfBleTrue h64
                exact ⟨hle, by decide, rfl, fun n hn => by
                  rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 16) hle⟩
            · cases h
              have hle := hcC_leOfBleTrue h32
              exact ⟨hle, by decide, rfl, fun n hn => by
                rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 8) hle⟩
          · cases h
            have hle := hcC_leOfBleTrue h16
            exact ⟨hle, by decide, rfl, fun n hn => by
              rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 4) hle⟩
        · cases h
          have hle := hcC_leOfBleTrue h8
          exact ⟨hle, by decide, rfl, fun n hn => by
            rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 2) hle⟩
      · cases h
        have hle := hcC_leOfBleTrue h4
        exact ⟨hle, by decide, rfl, fun n hn => by
          rw [hn] at hle; exact hcC_le_three_mul_of_raw_le_four_mul (m := 1) hle⟩
    · cases h
      have hle := hcC_leOfBleTrue h2
      exact ⟨hle, by decide, rfl, fun n hn => by
        rw [hn] at hle; exact Nat.le_trans (Nat.le_add_right n (n / 3)) hle⟩
  · cases h
    have hle := hcC_leOfBleTrue h1
    exact ⟨hle, by decide, rfl, fun n hn => by
      rw [hn] at hle; exact Nat.le_trans (Nat.le_add_right n (n / 3)) hle⟩

private theorem nextPow2HeaderMap_none_of_gt (x : Nat) (hgt : 32768 < x) :
    nextPow2HeaderMap x = none := by
  unfold nextPow2HeaderMap
  rw [hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 1 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 2 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 4 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 8 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 16 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 32 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 64 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 128 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 256 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 512 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 1024 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 2048 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 4096 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 8192 ≤ 32768) hgt),
      hcC_bleFalseOfLt (Nat.lt_of_le_of_lt (by decide : 16384 ≤ 32768) hgt),
      hcC_bleFalseOfLt hgt]
  rfl

private theorem nextPow2HeaderMap_some_of_le (x : Nat) (hle : x ≤ 32768) :
    ∃ r, nextPow2HeaderMap x = some r := by
  unfold nextPow2HeaderMap
  cases h1 : Nat.ble x 1
  · cases h2 : Nat.ble x 2
    · cases h4 : Nat.ble x 4
      · cases h8 : Nat.ble x 8
        · cases h16 : Nat.ble x 16
          · cases h32 : Nat.ble x 32
            · cases h64 : Nat.ble x 64
              · cases h128 : Nat.ble x 128
                · cases h256 : Nat.ble x 256
                  · cases h512 : Nat.ble x 512
                    · cases h1024 : Nat.ble x 1024
                      · cases h2048 : Nat.ble x 2048
                        · cases h4096 : Nat.ble x 4096
                          · cases h8192 : Nat.ble x 8192
                            · cases h16384 : Nat.ble x 16384
                              · rw [Nat.ble_eq_true_of_le hle]; exact ⟨32768, rfl⟩
                              · exact ⟨16384, rfl⟩
                            · exact ⟨8192, rfl⟩
                          · exact ⟨4096, rfl⟩
                        · exact ⟨2048, rfl⟩
                      · exact ⟨1024, rfl⟩
                    · exact ⟨512, rfl⟩
                  · exact ⟨256, rfl⟩
                · exact ⟨128, rfl⟩
              · exact ⟨64, rfl⟩
            · exact ⟨32, rfl⟩
          · exact ⟨16, rfl⟩
        · exact ⟨8, rfl⟩
      · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩

theorem headerMapTryReserve_safe : HeaderMapReserveSafe headerMapTryReserve := by
  intro curLen additional wordBound
  constructor
  · intro rawCap hSome
    unfold headerMapTryReserve at hSome
    cases hbound : (Nat.ble curLen wordBound && Nat.ble additional (wordBound - curLen)) with
    | false =>
      rw [hbound] at hSome; exact nomatch hSome
    | true =>
      rw [hbound] at hSome
      dsimp only at hSome
      have hCurLe : curLen ≤ wordBound := hcC_leOfBleTrue (CertComb.bool_and_left hbound)
      have hAddLe : additional ≤ wordBound - curLen :=
        hcC_leOfBleTrue (CertComb.bool_and_right hbound)
      have hSumLe : curLen + additional ≤ wordBound := by
        have h1 := Nat.add_le_add_left hAddLe curLen
        rw [Nat.add_sub_of_le hCurLe] at h1
        exact h1
      cases hzero : (curLen + additional == 0) with
      | true =>
        rw [hzero] at hSome
        cases hSome
        have hz : curLen + additional = 0 := of_decide_eq_true hzero
        exact ⟨hSumLe, Nat.zero_le HEADERMAP_MAX_SIZE, Or.inl rfl, by rw [hz]; exact Nat.le_refl 0⟩
      | false =>
        rw [hzero] at hSome
        unfold toRawCapacityChecked at hSome
        dsimp only at hSome
        cases hraw : (Nat.ble ((curLen + additional) / 3) (wordBound - (curLen + additional)) &&
                      Nat.ble (curLen + additional) wordBound) with
        | false =>
          rw [hraw] at hSome; exact nomatch hSome
        | true =>
          rw [hraw] at hSome
          have hP := nextPow2HeaderMap_props ((curLen + additional) + (curLen + additional) / 3) rawCap hSome
          exact ⟨hSumLe, hP.2.1, Or.inr (isPow2Nat_sound rawCap hP.2.2.1),
                 hP.2.2.2 (curLen + additional) rfl⟩
  · constructor
    · intro hBad
      cases hBad with
      | inl hovf =>
        unfold headerMapTryReserve
        cases hcur : Nat.ble curLen wordBound with
        | false => rw [Bool.false_and]; rfl
        | true =>
          have hCurLe : curLen ≤ wordBound := hcC_leOfBleTrue hcur
          have hAddGt : wordBound - curLen < additional := by
            have h1 : curLen + (wordBound - curLen) = wordBound := Nat.add_sub_of_le hCurLe
            have h2 : curLen + (wordBound - curLen) < curLen + additional := by
              rw [h1]; exact hovf
            exact Nat.lt_of_add_lt_add_left h2
          rw [hcC_bleFalseOfLt hAddGt, Bool.and_false]
          rfl
      | inr hTooBig =>
        unfold headerMapTryReserve
        cases hbound : (Nat.ble curLen wordBound && Nat.ble additional (wordBound - curLen)) with
        | false => rfl
        | true =>
          dsimp only
          cases hzero : (curLen + additional == 0) with
          | true =>
            have hz : curLen + additional = 0 := of_decide_eq_true hzero
            rw [hz] at hTooBig
            exact False.elim (Nat.not_lt_of_ge (Nat.zero_le HEADERMAP_MAX_SIZE) hTooBig)
          | false =>
            unfold toRawCapacityChecked
            dsimp only
            cases hraw : (Nat.ble ((curLen + additional) / 3) (wordBound - (curLen + additional)) &&
                          Nat.ble (curLen + additional) wordBound) with
            | false => rfl
            | true =>
              exact nextPow2HeaderMap_none_of_gt _ hTooBig
    · intro hWord hCap
      have hSumLe : curLen + additional ≤ wordBound :=
        Nat.le_trans (Nat.le_add_right _ _) hWord
      have hCurLe : curLen ≤ wordBound :=
        Nat.le_trans (Nat.le_add_right curLen additional) hSumLe
      have hAddLe : additional ≤ wordBound - curLen :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hSumLe)
      have hDivLe : (curLen + additional) / 3 ≤ wordBound - (curLen + additional) :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hWord)
      unfold headerMapTryReserve
      rw [Nat.ble_eq_true_of_le hCurLe, Nat.ble_eq_true_of_le hAddLe, Bool.true_and]
      dsimp only
      cases hzero : (curLen + additional == 0) with
      | true => exact ⟨0, rfl⟩
      | false =>
        unfold toRawCapacityChecked
        dsimp only
        rw [Nat.ble_eq_true_of_le hDivLe, Nat.ble_eq_true_of_le hSumLe, Bool.true_and]
        exact nextPow2HeaderMap_some_of_le _ hCap

theorem headerMapTryReserve_rejects_above_max_usable (curLen additional wordBound : Nat)
    (h : HEADERMAP_MAX_USABLE < curLen + additional) :
    headerMapTryReserve curLen additional wordBound = none := by
  apply (headerMapTryReserve_safe curLen additional wordBound).2.1
  right
  have hge : 24577 ≤ curLen + additional := h
  have hdiv : 8192 ≤ (curLen + additional) / 3 := Nat.div_le_div_right (c := 3) hge
  have hsum : 24577 + 8192 ≤ (curLen + additional) + (curLen + additional) / 3 :=
    Nat.add_le_add hge hdiv
  exact Nat.lt_of_lt_of_le (by decide : 32768 < 24577 + 8192) hsum

/-! ### H12: `CVE-2019-25009` (`GHSA-6rhx-hqxm-8p36`) — `HeaderMap::drain` Linear Ownership -/

theorem headerMapDrainLinearGate_safe : HeaderMapDrainLinearSafe headerMapDrainLinearGate := by
  intro postLen moved dropped
  cases postLen with
  | zero =>
    cases dropped with
    | zero =>
      exact ⟨fun h => by
               cases h with
               | inl hne => exact False.elim (hne rfl)
               | inr hpos => exact False.elim (Nat.not_lt_zero 0 hpos.2),
             fun _ _ => rfl⟩
    | succ d' =>
      cases moved with
      | zero =>
        exact ⟨fun h => by
                 cases h with
                 | inl hne => exact False.elim (hne rfl)
                 | inr hpos => exact False.elim (Nat.not_lt_zero 0 hpos.1),
               fun _ h => Nat.noConfusion h⟩
      | succ m' =>
        exact ⟨fun _ => rfl, fun _ h => Nat.noConfusion h⟩
  | succ p' =>
    exact ⟨fun _ => rfl, fun h => Nat.noConfusion h⟩

theorem headerMapDrainCleanSys_ind_safe (n : Nat) :
    ∀ s, Reachable (headerMapDrainCleanSys n) s → headerMapDrainIndInv s := by
  apply inv_holds_all_reachable (headerMapDrainCleanSys n) headerMapDrainIndInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨rfl, fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
  · intro s s' hInv hStep
    rcases hInv with ⟨hNoDbl, hActZero, hIdxZero⟩
    cases hStep with
    | beginDrain _ _ _ =>
      exact ⟨hNoDbl, fun _ => rfl, fun _ => rfl⟩
    | drainNext hAct _ =>
      have hZero : s.mapEntriesLen = 0 := hActZero hAct
      exact ⟨hNoDbl, fun _ => hZero, fun _ => hZero⟩
    | dropDrain _ =>
      exact ⟨hNoDbl, fun h => Bool.noConfusion h, fun _ => rfl⟩
    | forgetDrain hAct =>
      have hZero : s.mapEntriesLen = 0 := hActZero hAct
      exact ⟨hNoDbl, fun h => Bool.noConfusion h, fun _ => hZero⟩
    | dropMap _ _ =>
      cases hIdx : Nat.blt 0 s.drainIdx with
      | false =>
        dsimp only [headerMapDrainIndInv, HeaderMapDrainInvariant]
        rw [Bool.false_and, Bool.or_false]
        exact ⟨hNoDbl, fun _ => rfl, fun _ => rfl⟩
      | true =>
        have hPos : 0 < s.drainIdx := hcC_ltOfBltTrue hIdx
        have hZero : s.mapEntriesLen = 0 := hIdxZero hPos
        dsimp only [headerMapDrainIndInv, HeaderMapDrainInvariant]
        rw [hZero, hNoDbl]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem headerMapDrainCleanSys_safe (n : Nat) :
    ∀ s, Reachable (headerMapDrainCleanSys n) s → HeaderMapDrainInvariant s.doubleDropped :=
  fun s hr => (headerMapDrainCleanSys_ind_safe n s hr).1

theorem drainedSlotsDistinct_sound (slots : List Nat)
    (h : drainedSlotsDistinct slots = true) :
    ∀ i j (hi : i < slots.length) (hj : j < slots.length), i < j → slots[i] ≠ slots[j] := by
  intro i j hi hj hij heq
  have hpair := checkAllNatPairs_sound (fun a b => !decide (a = b)) slots h i j hi hj hij
  have hdecF : decide (slots[i] = slots[j]) = false := hcC_notEqTrueIffFalse hpair
  exact (of_decide_eq_false hdecF) heq

end HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety
