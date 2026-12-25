/-
  HyperCodeCert.Proofs.SlotAH1FramingSmuggling — Universal Soundness Proofs for H01-H06
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

namespace HyperCodeCert.Proofs.SlotAH1FramingSmuggling

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.Protocol
open ConstellationCore.MemLayout
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling

/-! ### Constructive zero-axiom Bool/Nat helpers -/

private theorem hcA_leOfBleTrue {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem hcA_ltOfBleFalse {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.decLe a b with
  | isFalse hnot => exact Nat.lt_of_not_ge hnot
  | isTrue hle =>
    have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
    rw [ht] at h
    exact Bool.noConfusion h

private theorem hcA_bleTrueOfLe {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

private theorem hcA_bleFalseOfLt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)

private theorem hcA_bltTrueOfLt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  hcA_bleTrueOfLe h

private theorem hcA_bltFalseOfLe {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  hcA_bleFalseOfLt (Nat.lt_succ_of_le h)

private theorem hcA_ltOfBltTrue {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  hcA_leOfBleTrue h

private theorem hcA_notEqTrueIffFalse {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

private theorem hcA_memAppendLeft {x : Nat} {xs ys : List Nat} (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem hcA_memAppendRight {x : Nat} (xs : List Nat) {ys : List Nat} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

/-! ### H01: `CVE-2020-35863` (`GHSA-h3qr-rq2j-74w4`) -/

theorem h1ServerDualFraming_safe : H1ServerDualFramingSafe h1ServerDualFraming := by
  intro hasTe hasCl
  cases hasTe with
  | false =>
    cases hasCl with
    | false => exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h⟩
    | true => exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h⟩
  | true =>
    cases hasCl with
    | false => exact ⟨fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ => rfl⟩
    | true => exact ⟨fun _ _ => rfl, fun h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩

theorem h1ServerDualFraming_clTeExclusive_bridge (hasTe hasCl : Bool)
    (hBoth : hasTe = true ∧ hasCl = true) :
    clTeExclusive hasCl hasTe = false ∧ h1ServerDualFraming hasTe hasCl = (true, false) := by
  rcases hBoth with ⟨hte, hcl⟩
  subst hte; subst hcl
  have hFalse : clTeExclusive true true = false := by
    cases h : clTeExclusive true true with
    | false => rfl
    | true => exact False.elim (clTeExclusive_rejects_dual_framing true true h ⟨rfl, rfl⟩)
  exact ⟨hFalse, rfl⟩

theorem h1ClientEmitChunked_safe : H1ClientGetUnknownBodySafe h1ClientEmitChunked := by
  intro isBodyless hasTe hasCl
  cases isBodyless with
  | false =>
    cases hasTe with
    | false =>
      cases hasCl with
      | false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ _ => rfl, fun _ h => Bool.noConfusion h⟩
      | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h, fun _ _ => rfl⟩
    | true =>
      cases hasCl with
      | false => exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      | true => exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true =>
    cases hasTe with
    | false =>
      cases hasCl with
      | false => exact ⟨fun _ _ _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
      | true => exact ⟨fun _ _ h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ _ => rfl⟩
    | true =>
      cases hasCl with
      | false => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      | true => exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem h1ConnCleanSys_safe :
    ∀ s, Reachable h1ConnCleanSys s → h1ConnSafeInv s := by
  apply inv_holds_all_reachable h1ConnCleanSys h1ConnSafeInv
  constructor
  · intro s hInit
    subst hInit
    exact ⟨rfl, rfl⟩
  · intro s s' hInv hStep
    cases hStep with
    | serveRequest hasTe hasCl _ =>
      rcases hInv with ⟨hExp, hReuse⟩
      cases hasTe with
      | false =>
        cases hasCl with
        | false =>
          dsimp only [h1ConnSafeInv, H1ConnDesyncInvariant, h1ServerDualFraming, clTeExclusive]
          rw [hExp, hReuse]; exact ⟨rfl, rfl⟩
        | true =>
          dsimp only [h1ConnSafeInv, H1ConnDesyncInvariant, h1ServerDualFraming, clTeExclusive]
          rw [hExp, hReuse]; exact ⟨rfl, rfl⟩
      | true =>
        cases hasCl with
        | false =>
          dsimp only [h1ConnSafeInv, H1ConnDesyncInvariant, h1ServerDualFraming, clTeExclusive]
          rw [hExp, hReuse]; exact ⟨rfl, rfl⟩
        | true =>
          dsimp only [h1ConnSafeInv, H1ConnDesyncInvariant, h1ServerDualFraming, clTeExclusive]
          rw [hExp, hReuse]; exact ⟨rfl, rfl⟩

/-! ### H02: `CVE-2021-21299` (`GHSA-6hfq-h8hq-87mf`) -/

private theorem h1TeFold_nonempty_true (b : Bool) (rest : List Bool) (isTe isCh : Bool) :
    (h1TeFold isTe isCh (b :: rest)).1 = true := by
  induction rest generalizing b isTe isCh with
  | nil => rfl
  | cons b2 rest2 ih =>
    exact ih b2 true b

private theorem h1TeFold_snd_eq_last :
    ∀ (b : Bool) (rest : List Bool) (isTe isCh : Bool),
      ((h1TeFold isTe isCh (b :: rest)).2 = true ↔ teEndsWithChunked (b :: rest)) := by
  intro b rest
  induction rest generalizing b with
  | nil =>
    intro isTe isCh
    exact ⟨fun h => h, fun h => h⟩
  | cons b2 rest2 ih =>
    intro isTe isCh
    exact ih b2 true b

theorem h1MultiTeChunkedGate_safe : H1MultiTeChunkedSafe h1MultiTeChunkedGate := by
  intro tes
  cases tes with
  | nil =>
    exact ⟨fun _ => rfl, fun hne _ => False.elim (hne rfl), fun h => False.elim h⟩
  | cons b rest =>
    refine ⟨(fun h => nomatch h), ?_, ?_⟩
    · intro _ hNotEnd
      unfold h1MultiTeChunkedGate
      dsimp only
      have h1 : (h1TeFold false false (b :: rest)).1 = true :=
        h1TeFold_nonempty_true b rest false false
      rw [h1]
      cases h2 : (h1TeFold false false (b :: rest)).2 with
      | false => rfl
      | true =>
        have hEnd : teEndsWithChunked (b :: rest) :=
          (h1TeFold_snd_eq_last b rest false false).1 h2
        exact False.elim (hNotEnd hEnd)
    · intro hEnd
      unfold h1MultiTeChunkedGate
      dsimp only
      have h1 : (h1TeFold false false (b :: rest)).1 = true :=
        h1TeFold_nonempty_true b rest false false
      have h2 : (h1TeFold false false (b :: rest)).2 = true :=
        (h1TeFold_snd_eq_last b rest false false).2 hEnd
      rw [h1, h2]
      rfl

/-! ### H03: `CVE-2021-32714` (`GHSA-5h46-h7hh-c6x9`) -/

private theorem hcA_mulFitsBound_iff (acc factor cap : Nat) (hgt1 : 1 < factor) :
    mulFitsBound acc factor cap = true ↔ acc * factor ≤ cap := by
  have hpos : 0 < factor := Nat.lt_trans (Nat.succ_pos 0) hgt1
  constructor
  · intro h
    unfold mulFitsBound at h
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hgt1))] at h
    exact nat_mul_le_of_le_div (of_decide_eq_true h)
  · intro hle
    unfold mulFitsBound
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hgt1))]
    have hdiv : acc ≤ cap / factor := by
      have h1 : (acc * factor) / factor ≤ cap / factor := Nat.div_le_div_right hle
      rw [Nat.mul_div_cancel acc hpos] at h1
      exact h1
    exact decide_eq_true hdiv

theorem chunkHexStep_safe : ChunkHexStepSafe chunkHexStep := by
  intro acc digit
  constructor
  · intro hBad
    cases hBad with
    | inl hge =>
      unfold chunkHexStep
      rw [hcA_bltFalseOfLe hge]
      rfl
    | inr hovf =>
      unfold chunkHexStep
      cases hd : Nat.blt digit 16 with
      | false => rfl
      | true =>
        cases hm : mulFitsBound acc 16 U64_MAX with
        | false => rfl
        | true =>
          have hmul : acc * 16 ≤ U64_MAX :=
            (hcA_mulFitsBound_iff acc 16 U64_MAX (by decide)).1 hm
          have hlt : U64_MAX - acc * 16 < digit := by
            have h1 : U64_MAX - acc * 16 + acc * 16 = U64_MAX := Nat.sub_add_cancel hmul
            have h2 : U64_MAX - acc * 16 + acc * 16 < acc * 16 + digit := by
              rw [h1]; exact hovf
            rw [Nat.add_comm (acc * 16) digit] at h2
            exact Nat.lt_of_add_lt_add_right h2
          dsimp only
          rw [hcA_bleFalseOfLt hlt]
          rfl
  · intro hdig hle
    unfold chunkHexStep
    have hd : Nat.blt digit 16 = true := hcA_bltTrueOfLt hdig
    have hmul : acc * 16 ≤ U64_MAX := Nat.le_trans (Nat.le_add_right (acc * 16) digit) hle
    have hm : mulFitsBound acc 16 U64_MAX = true :=
      (hcA_mulFitsBound_iff acc 16 U64_MAX (by decide)).2 hmul
    have hsub : digit ≤ U64_MAX - acc * 16 := by
      have h1 : digit + acc * 16 ≤ U64_MAX - acc * 16 + acc * 16 := by
        rw [Nat.sub_add_cancel hmul, Nat.add_comm]; exact hle
      exact Nat.le_of_add_le_add_right h1
    have hs : Nat.ble digit (U64_MAX - acc * 16) = true := hcA_bleTrueOfLe hsub
    rw [hd, hm]
    dsimp only
    rw [hs]
    rfl

theorem chunkHexStep_no_wraparound (acc digit v : Nat)
    (h : chunkHexStep acc digit = some v) :
    v = acc * 16 + digit ∧ v ≤ U64_MAX ∧ v % 18446744073709551616 = v := by
  cases Nat.decLt digit 16 with
  | isFalse hge =>
    have hnone := (chunkHexStep_safe acc digit).1 (Or.inl (Nat.le_of_not_lt hge))
    rw [hnone] at h
    exact nomatch h
  | isTrue hlt =>
    cases Nat.decLe (acc * 16 + digit) U64_MAX with
    | isFalse hovf =>
      have hnone := (chunkHexStep_safe acc digit).1 (Or.inr (Nat.lt_of_not_ge hovf))
      rw [hnone] at h
      exact nomatch h
    | isTrue hle =>
      have hsome := (chunkHexStep_safe acc digit).2 hlt hle
      rw [hsome] at h
      cases h
      have hltPow : acc * 16 + digit < 18446744073709551616 :=
        Nat.lt_succ_of_le hle
      exact ⟨rfl, hle, Nat.mod_eq_of_lt hltPow⟩

/-! ### H04: `CVE-2021-32715` (`GHSA-f3pg-qwvg-p99c`) -/

private theorem isAsciiDigitByte_iff (b : Nat) :
    isAsciiDigitByte b = true ↔ (48 ≤ b ∧ b ≤ 57) := by
  constructor
  · intro h
    unfold isAsciiDigitByte at h
    exact ⟨hcA_leOfBleTrue (CertComb.bool_and_left h),
           hcA_leOfBleTrue (CertComb.bool_and_right h)⟩
  · intro ⟨hlo, hhi⟩
    unfold isAsciiDigitByte
    rw [hcA_bleTrueOfLe hlo, hcA_bleTrueOfLe hhi]
    rfl

private theorem decimalValue_ge_acc :
    ∀ (bs : List Nat) (acc : Nat), acc ≤ decimalValue bs acc := by
  intro bs
  induction bs with
  | nil =>
    intro acc
    exact Nat.le_refl acc
  | cons b rest ih =>
    intro acc
    have hstep : acc ≤ acc * 10 + (b - 48) := by
      have h1 : acc ≤ acc * 10 := by
        have hm : acc * 1 ≤ acc * 10 := Nat.mul_le_mul_left acc (Nat.succ_le_succ (Nat.zero_le 9))
        rw [Nat.mul_one] at hm
        exact hm
      exact Nat.le_trans h1 (Nat.le_add_right (acc * 10) (b - 48))
    exact Nat.le_trans hstep (ih (acc * 10 + (b - 48)))

private theorem contentLengthStep_iff (acc b : Nat) :
    ((¬ (48 ≤ b ∧ b ≤ 57) ∨ U64_MAX < acc * 10 + (b - 48)) → contentLengthStep acc b = none) ∧
    ((48 ≤ b ∧ b ≤ 57) → acc * 10 + (b - 48) ≤ U64_MAX →
      contentLengthStep acc b = some (acc * 10 + (b - 48))) := by
  constructor
  · intro hBad
    cases hBad with
    | inl hNotDig =>
      unfold contentLengthStep
      cases hd : isAsciiDigitByte b with
      | false => rfl
      | true => exact False.elim (hNotDig ((isAsciiDigitByte_iff b).1 hd))
    | inr hovf =>
      unfold contentLengthStep
      cases hd : isAsciiDigitByte b with
      | false => rfl
      | true =>
        cases hm : mulFitsBound acc 10 U64_MAX with
        | false => rfl
        | true =>
          have hmul : acc * 10 ≤ U64_MAX :=
            (hcA_mulFitsBound_iff acc 10 U64_MAX (by decide)).1 hm
          have hlt : U64_MAX - acc * 10 < b - 48 := by
            have h1 : U64_MAX - acc * 10 + acc * 10 = U64_MAX := Nat.sub_add_cancel hmul
            have h2 : U64_MAX - acc * 10 + acc * 10 < acc * 10 + (b - 48) := by
              rw [h1]; exact hovf
            rw [Nat.add_comm (acc * 10) (b - 48)] at h2
            exact Nat.lt_of_add_lt_add_right h2
          dsimp only
          rw [hcA_bleFalseOfLt hlt]
          rfl
  · intro hDig hle
    unfold contentLengthStep
    rw [(isAsciiDigitByte_iff b).2 hDig]
    have hmul : acc * 10 ≤ U64_MAX := Nat.le_trans (Nat.le_add_right (acc * 10) (b - 48)) hle
    rw [(hcA_mulFitsBound_iff acc 10 U64_MAX (by decide)).2 hmul]
    dsimp only
    have hsub : b - 48 ≤ U64_MAX - acc * 10 := by
      have h1 : (b - 48) + acc * 10 ≤ U64_MAX - acc * 10 + acc * 10 := by
        rw [Nat.sub_add_cancel hmul, Nat.add_comm]; exact hle
      exact Nat.le_of_add_le_add_right h1
    rw [hcA_bleTrueOfLe hsub]
    rfl

private theorem parseContentLengthAux_sound :
    ∀ (bs : List Nat) (acc : Nat), acc ≤ U64_MAX →
      ((¬ allAsciiDigits bs ∨ U64_MAX < decimalValue bs acc) →
        parseContentLengthAux acc bs = none) ∧
      (allAsciiDigits bs → decimalValue bs acc ≤ U64_MAX →
        parseContentLengthAux acc bs = some (decimalValue bs acc)) := by
  intro bs
  induction bs with
  | nil =>
    intro acc hAcc
    constructor
    · intro hBad
      cases hBad with
      | inl hnd => exact False.elim (hnd True.intro)
      | inr hovf => exact False.elim (Nat.not_lt_of_ge hAcc hovf)
    · intro _ _
      rfl
  | cons b rest ih =>
    intro acc _
    constructor
    · intro hBad
      cases hBad with
      | inl hNotAll =>
        cases Nat.decLe 48 b with
        | isFalse hlo =>
          have hnd : ¬ (48 ≤ b ∧ b ≤ 57) := fun h => hlo h.1
          unfold parseContentLengthAux
          rw [(contentLengthStep_iff acc b).1 (Or.inl hnd)]
        | isTrue hlo =>
          cases Nat.decLe b 57 with
          | isFalse hhi =>
            have hnd : ¬ (48 ≤ b ∧ b ≤ 57) := fun h => hhi h.2
            unfold parseContentLengthAux
            rw [(contentLengthStep_iff acc b).1 (Or.inl hnd)]
          | isTrue hhi =>
            have hRestNot : ¬ allAsciiDigits rest := fun hr => hNotAll ⟨⟨hlo, hhi⟩, hr⟩
            cases Nat.decLe (acc * 10 + (b - 48)) U64_MAX with
            | isFalse hovf =>
              unfold parseContentLengthAux
              rw [(contentLengthStep_iff acc b).1 (Or.inr (Nat.lt_of_not_ge hovf))]
            | isTrue hle =>
              unfold parseContentLengthAux
              rw [(contentLengthStep_iff acc b).2 ⟨hlo, hhi⟩ hle]
              exact (ih (acc * 10 + (b - 48)) hle).1 (Or.inl hRestNot)
      | inr hovf =>
        cases Nat.decLe 48 b with
        | isFalse hlo =>
          unfold parseContentLengthAux
          rw [(contentLengthStep_iff acc b).1 (Or.inl (fun h => hlo h.1))]
        | isTrue hlo =>
          cases Nat.decLe b 57 with
          | isFalse hhi =>
            unfold parseContentLengthAux
            rw [(contentLengthStep_iff acc b).1 (Or.inl (fun h => hhi h.2))]
          | isTrue hhi =>
            cases Nat.decLe (acc * 10 + (b - 48)) U64_MAX with
            | isFalse hovfStep =>
              unfold parseContentLengthAux
              rw [(contentLengthStep_iff acc b).1 (Or.inr (Nat.lt_of_not_ge hovfStep))]
            | isTrue hleStep =>
              unfold parseContentLengthAux
              rw [(contentLengthStep_iff acc b).2 ⟨hlo, hhi⟩ hleStep]
              exact (ih (acc * 10 + (b - 48)) hleStep).1 (Or.inr hovf)
    · intro ⟨hbDig, hRestDig⟩ hleTotal
      have hStepLe : acc * 10 + (b - 48) ≤ U64_MAX :=
        Nat.le_trans (decimalValue_ge_acc rest (acc * 10 + (b - 48))) hleTotal
      unfold parseContentLengthAux
      rw [(contentLengthStep_iff acc b).2 hbDig hStepLe]
      exact (ih (acc * 10 + (b - 48)) hStepLe).2 hRestDig hleTotal

theorem parseContentLengthDigits_safe : ContentLengthDigitsSafe parseContentLengthDigits := by
  intro bs
  cases bs with
  | nil =>
    exact ⟨fun _ => rfl, fun hne _ _ => False.elim (hne rfl)⟩
  | cons b rest =>
    constructor
    · intro hBad
      cases hBad with
      | inl hemp => exact nomatch hemp
      | inr hBad2 =>
        exact (parseContentLengthAux_sound (b :: rest) 0 (Nat.zero_le U64_MAX)).1 hBad2
    · intro _ hDig hLe
      exact (parseContentLengthAux_sound (b :: rest) 0 (Nat.zero_le U64_MAX)).2 hDig hLe

theorem parseContentLengthDigits_rejects_plus (rest : List Nat) :
    parseContentLengthDigits (43 :: rest) = none := by
  apply (parseContentLengthDigits_safe (43 :: rest)).1
  right; left
  intro h
  exact Nat.not_lt_of_ge h.1.1 (by decide)

theorem parseContentLengthDigits_rejects_crlf (rest : List Nat) :
    parseContentLengthDigits (13 :: rest) = none ∧ parseContentLengthDigits (10 :: rest) = none := by
  constructor
  · apply (parseContentLengthDigits_safe (13 :: rest)).1
    right; left; intro h; exact Nat.not_lt_of_ge h.1.1 (by decide)
  · apply (parseContentLengthDigits_safe (10 :: rest)).1
    right; left; intro h; exact Nat.not_lt_of_ge h.1.1 (by decide)

/-! ### H05: `CVE-2017-18587` (`GHSA-q89x-f52w-6hj2`) -/

private theorem isHeaderCtl_false_iff (b : Nat) :
    (!isHeaderCtl b) = true ↔ (b = 9 ∨ (32 ≤ b ∧ b ≠ 127)) := by
  constructor
  · intro h
    have hctlF : isHeaderCtl b = false := hcA_notEqTrueIffFalse h
    unfold isHeaderCtl at hctlF
    have hNot : ¬ ((b < 32 ∧ b ≠ 9) ∨ b = 127) := of_decide_eq_false hctlF
    cases Nat.decLt b 32 with
    | isTrue hlt =>
      cases Nat.decEq b 9 with
      | isTrue heq => exact Or.inl heq
      | isFalse hne => exact False.elim (hNot (Or.inl ⟨hlt, hne⟩))
    | isFalse hge =>
      exact Or.inr ⟨Nat.le_of_not_lt hge, fun h127 => hNot (Or.inr h127)⟩
  · intro h
    unfold isHeaderCtl
    have hNot : ¬ ((b < 32 ∧ b ≠ 9) ∨ b = 127) := by
      intro hbad
      cases h with
      | inl h9 =>
        subst h9
        cases hbad with
        | inl hlt => exact hlt.2 rfl
        | inr h127 => exact nomatch h127
      | inr h32 =>
        cases hbad with
        | inl hlt => exact Nat.not_lt_of_ge h32.1 hlt.1
        | inr h127 => exact h32.2 h127
    rw [decide_eq_false hNot]
    rfl

private theorem isHeaderValueByteValid_iff (allowOpaque : Bool) (b : Nat) :
    isHeaderValueByteValid allowOpaque b = true ↔ validHeaderByte allowOpaque b := by
  cases allowOpaque with
  | false =>
    constructor
    · intro h
      unfold isHeaderValueByteValid at h
      have h1 := (isHeaderCtl_false_iff b).1 (CertComb.bool_and_left h)
      have h2 : b ≤ 126 := hcA_leOfBleTrue (CertComb.bool_and_right h)
      cases h1 with
      | inl h9 => exact Or.inl h9
      | inr h32 => exact Or.inr (Or.inl ⟨h32.1, h2⟩)
    · intro h
      unfold isHeaderValueByteValid
      cases h with
      | inl h9 => subst h9; rfl
      | inr hrest =>
        cases hrest with
        | inl hvis =>
          have hne127 : b ≠ 127 := fun heq => by
            rw [heq] at hvis
            exact Nat.not_lt_of_ge hvis.2 (by decide)
          rw [(isHeaderCtl_false_iff b).2 (Or.inr ⟨hvis.1, hne127⟩), hcA_bleTrueOfLe hvis.2]
          rfl
        | inr hop => exact Bool.noConfusion hop.1
  | true =>
    constructor
    · intro h
      unfold isHeaderValueByteValid at h
      have h1 := (isHeaderCtl_false_iff b).1 (CertComb.bool_and_left h)
      have hb255 : b ≤ 255 := of_decide_eq_true (CertComb.bool_and_right h)
      cases h1 with
      | inl h9 => exact Or.inl h9
      | inr h32 =>
        cases Nat.decLe b 126 with
        | isTrue hle126 => exact Or.inr (Or.inl ⟨h32.1, hle126⟩)
        | isFalse hgt126 =>
          have hge127 : 127 ≤ b := Nat.lt_of_not_ge hgt126
          have hge128 : 128 ≤ b := by
            cases Nat.eq_or_lt_of_le hge127 with
            | inl heq => exact False.elim (h32.2 heq.symm)
            | inr hlt => exact hlt
          exact Or.inr (Or.inr ⟨rfl, hge128, hb255⟩)
    · intro h
      unfold isHeaderValueByteValid
      cases h with
      | inl h9 => subst h9; rfl
      | inr hrest =>
        cases hrest with
        | inl hvis =>
          have hne127 : b ≠ 127 := fun heq => by
            rw [heq] at hvis
            exact Nat.not_lt_of_ge hvis.2 (by decide)
          have hle255 : b ≤ 255 := Nat.le_trans hvis.2 (by decide)
          have hisb : isByte b = true := decide_eq_true hle255
          rw [(isHeaderCtl_false_iff b).2 (Or.inr ⟨hvis.1, hne127⟩), hisb]
          rfl
        | inr hop =>
          rcases hop with ⟨_, hge128, hle255⟩
          have hge32 : 32 ≤ b := Nat.le_trans (by decide : 32 ≤ 128) hge128
          have hne127 : b ≠ 127 := fun heq => by
            rw [heq] at hge128
            exact Nat.not_lt_of_ge hge128 (by decide)
          have hisb : isByte b = true := decide_eq_true hle255
          rw [(isHeaderCtl_false_iff b).2 (Or.inr ⟨hge32, hne127⟩), hisb]
          rfl

private theorem allValidHeaderBytes_iff_mem (allowOpaque : Bool) :
    ∀ bs, allValidHeaderBytes allowOpaque bs ↔ (∀ b, b ∈ bs → validHeaderByte allowOpaque b) := by
  intro bs
  induction bs with
  | nil =>
    exact ⟨(fun _ _ h => nomatch h), (fun _ => True.intro)⟩
  | cons x xs ih =>
    constructor
    · intro ⟨hx, hxs⟩ b hmem
      cases hmem with
      | head => exact hx
      | tail _ htail => exact (ih.1 hxs) b htail
    · intro hall
      exact ⟨hall x (List.Mem.head xs), ih.2 (fun b hm => hall b (List.Mem.tail x hm))⟩

theorem headerValueBytesGate_safe : HeaderValueBytesSafe headerValueBytesGate := by
  intro allowOpaque bs
  constructor
  · intro hNotValid
    cases hg : headerValueBytesGate allowOpaque bs with
    | false => rfl
    | true =>
      have hall : ∀ b, b ∈ bs → isHeaderValueByteValid allowOpaque b = true :=
        checkAll_sound (isHeaderValueByteValid allowOpaque) bs hg
      have hv : allValidHeaderBytes allowOpaque bs :=
        (allValidHeaderBytes_iff_mem allowOpaque bs).2
          (fun b hm => (isHeaderValueByteValid_iff allowOpaque b).1 (hall b hm))
      exact False.elim (hNotValid hv)
  · intro hValid
    unfold headerValueBytesGate
    apply checkAll_complete
    intro b hm
    exact (isHeaderValueByteValid_iff allowOpaque b).2
      ((allValidHeaderBytes_iff_mem allowOpaque bs).1 hValid b hm)

theorem headerValueBytesGate_implies_noCrLf (allowOpaque : Bool) (bs : List Nat)
    (h : headerValueBytesGate allowOpaque bs = true) :
    noCtlHeader bs = true ∧ noCrLfInject bs = true := by
  have hNoCtl : noCtlHeader bs = true := by
    induction bs with
    | nil => rfl
    | cons x xs ih =>
      unfold headerValueBytesGate checkAll at h
      have hx : isHeaderValueByteValid allowOpaque x = true := CertComb.bool_and_left h
      have hxs : headerValueBytesGate allowOpaque xs = true := CertComb.bool_and_right h
      have hNotCtl : (!isHeaderCtl x) = true := by
        cases allowOpaque with
        | false => exact CertComb.bool_and_left hx
        | true => exact CertComb.bool_and_left hx
      unfold noCtlHeader
      rw [hNotCtl, ih hxs]
      rfl
  exact ⟨hNoCtl, noCtlHeader_implies_noCrLf bs hNoCtl⟩

theorem headerValueBytesGate_rejects_crlf_smuggling (allowOpaque : Bool) (pfx sfx : List Nat) :
    headerValueBytesGate allowOpaque (pfx ++ [13, 10] ++ sfx) = false := by
  cases h : headerValueBytesGate allowOpaque (pfx ++ [13, 10] ++ sfx) with
  | false => rfl
  | true =>
    have hNoCrLf := (headerValueBytesGate_implies_noCrLf allowOpaque _ h).2
    have hCrMem : (13 : Nat) ∈ pfx ++ [13, 10] ++ sfx :=
      hcA_memAppendLeft (hcA_memAppendRight pfx (List.Mem.head [10]))
    have hBad := ByteSec.noCrLfInject_sound _ hNoCrLf 13 hCrMem
    exact False.elim (hBad.1 rfl)

/-! ### H06: `GHSA-f67m-9j94-qv9j` -/

theorem h1HeaderIndicesInitGate_safe : H1HeaderIndicesInitSafe h1HeaderIndicesInitGate := by
  intro headersLen slotCap nameStart nameLen bufLen
  constructor
  · intro hBad
    unfold h1HeaderIndicesInitGate H1_MAX_HEADER_NAME_BOUND
    cases hBad with
    | inl hCap =>
      rw [hcA_bleFalseOfLt hCap]; rfl
    | inr hBad2 =>
      cases hBad2 with
      | inl hName =>
        rw [hcA_bltFalseOfLe hName, Bool.and_false, Bool.false_and]
      | inr hBuf =>
        cases hsb : sliceInBounds nameStart nameLen bufLen with
        | false => rw [Bool.and_false]
        | true =>
          have hwin := sliceInBounds_sound nameStart nameLen bufLen hsb
          exact False.elim (Nat.not_lt_of_ge hwin.2.2 hBuf)
  · intro hCap hName hBuf
    unfold h1HeaderIndicesInitGate H1_MAX_HEADER_NAME_BOUND
    have hwin : noOverflowWindow nameStart nameLen bufLen :=
      ⟨Nat.le_trans (Nat.le_add_right nameStart nameLen) hBuf,
       Nat.le_trans (Nat.le_add_left nameLen nameStart) hBuf,
       hBuf⟩
    rw [hcA_bleTrueOfLe hCap, hcA_bltTrueOfLt hName, sliceInBounds_complete nameStart nameLen bufLen hwin]
    rfl

theorem checkHeaderSpansBatch_sound (bufLen : Nat) (spans : List (Nat × Nat))
    (h : checkHeaderSpansBatch bufLen spans = true) :
    ∀ i (hi : i < spans.length),
      (spans[i]).2 < H1_MAX_HEADER_NAME_BOUND ∧
      (spans[i]).1 + (spans[i]).2 ≤ bufLen := by
  intro i hi
  have hItem : headerSpanValid bufLen spans[i] = true := by
    have hlen : (List.replicate spans.length bufLen).length = spans.length :=
      List.length_replicate
    have hiRep : i < (List.replicate spans.length bufLen).length := by
      rw [hlen]; exact hi
    have hv := checkAllValid_getElem_sound (fun cap sp => headerSpanValid cap sp)
      (List.replicate spans.length bufLen) spans h i hiRep hi
    rw [List.getElem_replicate] at hv
    exact hv
  unfold headerSpanValid at hItem
  exact ⟨hcA_ltOfBltTrue (CertComb.bool_and_left hItem),
         (sliceInBounds_sound _ _ _ (CertComb.bool_and_right hItem)).2.2⟩

end HyperCodeCert.Proofs.SlotAH1FramingSmuggling
