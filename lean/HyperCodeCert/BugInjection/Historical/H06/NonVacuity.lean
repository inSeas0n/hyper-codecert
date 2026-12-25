/-
  HyperCodeCert.BugInjection.Historical.H06.NonVacuity — Clean Model Non-Vacuity (GHSA-f67m-9j94-qv9j)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H06

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_accepts_65535 : h1HeaderIndicesInitGate 1 10 18 65535 70000 = true := rfl
theorem clean_rejects_65536 : h1HeaderIndicesInitGate 1 10 18 65536 70000 = false := rfl

theorem spec_satisfiable : ∃ fn, H1HeaderIndicesInitSafe fn :=
  ⟨h1HeaderIndicesInitGate, h1HeaderIndicesInitGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H06
