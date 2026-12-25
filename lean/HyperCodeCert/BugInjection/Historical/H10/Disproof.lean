/-
  HyperCodeCert.BugInjection.Historical.H10.Disproof — Reverted H10 Violates Tier-1 Spec (CVE-2023-26964)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H10.Witness

namespace HyperCodeCert.BugInjection.Historical.H10

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem buggy_not_safe : ¬ H2RemotePendingResetSafe buggyH2RemotePendingResetGate := by
  intro hSafe
  have hRej := (hSafe true 4 4).1 rfl (Nat.le_refl 4)
  rw [buggy_allows_unbounded_pending_resets] at hRej
  exact Bool.noConfusion hRej

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable (h2StreamReclaimRevertedSys 1 0) s → h2StreamReclaimSafeInv s) := by
  intro hAll
  rcases buggy_reverted_reaches_breach with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H10
