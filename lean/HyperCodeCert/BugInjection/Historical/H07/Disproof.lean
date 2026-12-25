/-
  HyperCodeCert.BugInjection.Historical.H07.Disproof — Reverted H07 Violates Tier-1 Spec (GHSA-q83h-524g-xf6h)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H07.Witness

namespace HyperCodeCert.BugInjection.Historical.H07

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem buggy_not_safe : ¬ H2EmptyDataGateSafe buggyH2EmptyDataGate := by
  intro hSafe
  have hRej := (hSafe 101 100).1 (by decide)
  rw [buggy_accepts_over_cap] at hRej
  exact Bool.noConfusion hRej

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable (h2EmptyDataRevertedSys 0) s → h2EmptyDataSafeInv s) := by
  intro hAll
  rcases buggy_reverted_reaches_flood with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H07
