/-
  HyperCodeCert.BugInjection.Historical.H12.Witness — CVE-2019-25009 / GHSA-6rhx-hqxm-8p36
  Reverts upfront `self.entries.set_len(0)` in `HeaderMap::drain` (http/src/header/map.rs),
  causing double-drop when `Drain` is partially consumed and forgotten (`mem::forget`).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.BugInjection.Historical.H12

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

/-- Reverted H12 gate: ignores non-zero `postDrainEntriesLen` and dual ownership drop counts. -/
def buggyHeaderMapDrainLinearGate (_postLen _moved _dropped : Nat) : Bool := true

/-- Reverted operational `HeaderMapDrainSys` (`zeroEntriesUpfront = false`):
    defers `mapEntriesLen := 0` until `dropDrain`, exposing double-drop on `forgetDrain` + `dropMap`. -/
def headerMapDrainRevertedSys (n : Nat) : TransSys HeaderMapDrainState :=
  { init := fun s => s = headerMapDrainInit n, step := HeaderMapDrainStep false }

theorem buggy_accepts_double_drop_state :
    buggyHeaderMapDrainLinearGate 2 1 2 = true := rfl

theorem buggy_reverted_reaches_double_drop :
    ∃ s, Reachable (headerMapDrainRevertedSys 2) s ∧ ¬ HeaderMapDrainInvariant s.doubleDropped := by
  let s0 := headerMapDrainInit 2
  let s1 : HeaderMapDrainState := {
    initialLen := 2, mapEntriesLen := 2, drainIdx := 0,
    drainActive := true, drainForgotten := false, mapDropped := false, doubleDropped := false
  }
  let s2 : HeaderMapDrainState := {
    initialLen := 2, mapEntriesLen := 2, drainIdx := 1,
    drainActive := true, drainForgotten := false, mapDropped := false, doubleDropped := false
  }
  let s3 : HeaderMapDrainState := {
    initialLen := 2, mapEntriesLen := 2, drainIdx := 1,
    drainActive := false, drainForgotten := true, mapDropped := false, doubleDropped := false
  }
  let s4 : HeaderMapDrainState := {
    initialLen := 2, mapEntriesLen := 0, drainIdx := 1,
    drainActive := false, drainForgotten := true, mapDropped := true, doubleDropped := true
  }
  refine ⟨s4, ?_, ?_⟩
  · apply Reachable.step (s := s3)
    · apply Reachable.step (s := s2)
      · apply Reachable.step (s := s1)
        · apply Reachable.step (s := s0)
          · exact Reachable.init rfl
          · exact HeaderMapDrainStep.beginDrain s0 rfl rfl rfl
        · exact HeaderMapDrainStep.drainNext s1 rfl (by decide)
      · exact HeaderMapDrainStep.forgetDrain s2 rfl
    · exact HeaderMapDrainStep.dropMap s3 rfl rfl
  · intro hSafe
    exact Bool.noConfusion hSafe

end HyperCodeCert.BugInjection.Historical.H12
