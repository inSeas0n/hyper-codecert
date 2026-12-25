/-
  HyperCodeCert.BugInjection.Historical.H12.NonVacuity — Clean Model Non-Vacuity (CVE-2019-25009)
-/
import HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.BugInjection.Historical.H12

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
open HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

theorem clean_accepts_zeroed_entries : headerMapDrainLinearGate 0 2 0 = true := rfl
theorem clean_rejects_nonzero_entries : headerMapDrainLinearGate 2 1 2 = false := rfl

theorem spec_satisfiable : ∃ fn, HeaderMapDrainLinearSafe fn :=
  ⟨headerMapDrainLinearGate, headerMapDrainLinearGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H12
