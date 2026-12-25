/-
  HyperCodeCert.BugInjection.Historical.H09.Witness — GHSA-8r5v-vm4m-4g25
  Reverts `can_inc_num_local_error_resets` in h2/src/proto/streams/counts.rs to always return `true`.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H09

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

/-- Reverted H09 gate: permits unbounded locally generated error `RST_STREAM` frames. -/
def buggyH2LocalErrorResetGate (_curResets _maxResets : Nat) : Bool := true

def h2ResetBudgetRevertedSys (maxResets : Nat) : TransSys H2ResetBudgetState :=
  { init := fun s => s = h2ResetBudgetInit maxResets, step := H2ResetBudgetStep buggyH2LocalErrorResetGate }

theorem buggy_ignores_local_reset_cap :
    buggyH2LocalErrorResetGate 4 4 = true := rfl

theorem buggy_reverted_reaches_breach :
    ∃ s, Reachable (h2ResetBudgetRevertedSys 0) s ∧ ¬ h2ResetBudgetSafeInv s := by
  let s1 : H2ResetBudgetState := {
    localErrorResets := 1, maxLocalErrorResets := 0,
    goAwaySent := false, budgetBreached := true
  }
  refine ⟨s1, ?_, ?_⟩
  · apply Reachable.step (s := h2ResetBudgetInit 0)
    · exact Reachable.init rfl
    · exact H2ResetBudgetStep.triggerLocalErrorReset (h2ResetBudgetInit 0) rfl
  · intro hSafe
    exact Bool.noConfusion hSafe.2

end HyperCodeCert.BugInjection.Historical.H09
