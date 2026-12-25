/-
  HyperCodeCert.BugInjection.Historical.H09.Disproof — Reverted H09 Violates Tier-1 Spec (GHSA-8r5v-vm4m-4g25)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H09.Witness

namespace HyperCodeCert.BugInjection.Historical.H09

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem buggy_not_safe : ¬ H2LocalErrorResetCapSafe buggyH2LocalErrorResetGate := by
  intro hSafe
  have hRej := (hSafe 4 4).1 (Nat.le_refl 4)
  rw [buggy_ignores_local_reset_cap] at hRej
  exact Bool.noConfusion hRej

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable (h2ResetBudgetRevertedSys 0) s → h2ResetBudgetSafeInv s) := by
  intro hAll
  rcases buggy_reverted_reaches_breach with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H09
