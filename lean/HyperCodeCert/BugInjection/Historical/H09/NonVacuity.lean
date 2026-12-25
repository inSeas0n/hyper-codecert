/-
  HyperCodeCert.BugInjection.Historical.H09.NonVacuity — Clean Model Non-Vacuity (GHSA-8r5v-vm4m-4g25)
-/
import HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H09

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

theorem clean_allows_below_cap : h2LocalErrorResetGate 3 4 = true := rfl
theorem clean_denies_at_cap : h2LocalErrorResetGate 4 4 = false := rfl

theorem spec_satisfiable : ∃ fn, H2LocalErrorResetCapSafe fn :=
  ⟨h2LocalErrorResetGate, h2LocalErrorResetGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H09
