/-
  HyperCodeCert.BugInjection.Historical.H04.NonVacuity — Clean Model Non-Vacuity (CVE-2021-32715)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H04

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_parses_42 : parseContentLengthDigits [52, 50] = some 42 := rfl
theorem clean_rejects_plus_five : parseContentLengthDigits [43, 53] = none := rfl

theorem spec_satisfiable : ∃ fn, ContentLengthDigitsSafe fn :=
  ⟨parseContentLengthDigits, parseContentLengthDigits_safe⟩

end HyperCodeCert.BugInjection.Historical.H04
