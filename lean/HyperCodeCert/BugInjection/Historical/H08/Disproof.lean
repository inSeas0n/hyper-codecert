/-
  HyperCodeCert.BugInjection.Historical.H08.Disproof — Reverted H08 Violates Tier-1 Spec (GHSA-q6cp-qfwq-4gcv)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H08.Witness

namespace HyperCodeCert.BugInjection.Historical.H08

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem buggy_not_safe : ¬ H2ContinuationFloodSafe buggyH2ContinuationFloodGate := by
  intro hSafe
  have hRej := (hSafe false 5 5).2.1 rfl (by decide)
  rw [buggy_accepts_continuation_flood] at hRej
  exact Bool.noConfusion hRej

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable (h2ContinuationRevertedSys 0) s → h2ContinuationSafeInv s) := by
  intro hAll
  rcases buggy_reverted_reaches_flood with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H08
