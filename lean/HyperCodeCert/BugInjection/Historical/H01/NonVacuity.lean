/-
  HyperCodeCert.BugInjection.Historical.H01.NonVacuity — Clean Model Non-Vacuity (CVE-2020-35863)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H01

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_strips_dual_te_cl : h1ServerDualFraming true true = (true, false) := rfl
theorem clean_keeps_single_cl : h1ServerDualFraming false true = (false, true) := rfl
theorem clean_get_no_chunked : h1ClientEmitChunked true false false = false := rfl
theorem clean_post_chunked : h1ClientEmitChunked false false false = true := rfl

theorem spec_satisfiable : ∃ fn, H1ServerDualFramingSafe fn :=
  ⟨h1ServerDualFraming, h1ServerDualFraming_safe⟩

theorem spec_get_satisfiable : ∃ fn, H1ClientGetUnknownBodySafe fn :=
  ⟨h1ClientEmitChunked, h1ClientEmitChunked_safe⟩

end HyperCodeCert.BugInjection.Historical.H01
