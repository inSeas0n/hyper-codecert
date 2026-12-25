/-
  HyperCodeCert.BugInjection.Historical.H07.NonVacuity — Clean Model Non-Vacuity (GHSA-q83h-524g-xf6h)
-/
import HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H07

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

theorem clean_accepts_at_cap : h2EmptyDataGate 100 100 = true := rfl
theorem clean_rejects_over_cap : h2EmptyDataGate 101 100 = false := rfl

theorem spec_satisfiable : ∃ fn, H2EmptyDataGateSafe fn :=
  ⟨h2EmptyDataGate, h2EmptyDataGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H07
