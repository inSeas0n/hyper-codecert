/-
  HyperCodeCert.BugInjection.Historical.H08.NonVacuity — Clean Model Non-Vacuity (GHSA-q6cp-qfwq-4gcv)
-/
import HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H08

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

theorem clean_accepts_fifth_cont : h2ContinuationFloodGate false 4 5 = true := rfl
theorem clean_rejects_sixth_cont : h2ContinuationFloodGate false 5 5 = false := rfl

theorem spec_satisfiable : ∃ fn, H2ContinuationFloodSafe fn :=
  ⟨h2ContinuationFloodGate, h2ContinuationFloodGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H08
