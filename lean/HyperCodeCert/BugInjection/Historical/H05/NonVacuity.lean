/-
  HyperCodeCert.BugInjection.Historical.H05.NonVacuity — Clean Model Non-Vacuity (CVE-2017-18587)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H05

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_accepts_ascii : headerValueBytesGate false [104, 101, 108, 108, 111] = true := rfl
theorem clean_rejects_crlf : headerValueBytesGate false [111, 107, 13, 10] = false := rfl

theorem spec_satisfiable : ∃ fn, HeaderValueBytesSafe fn :=
  ⟨headerValueBytesGate, headerValueBytesGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H05
