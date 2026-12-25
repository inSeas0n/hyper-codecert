/-
  HyperCodeCert.BugInjection.Historical.H02.NonVacuity — Clean Model Non-Vacuity (CVE-2021-21299)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H02

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_accepts_single_chunked : h1MultiTeChunkedGate [true] = true := rfl
theorem clean_accepts_gzip_then_chunked : h1MultiTeChunkedGate [false, true] = true := rfl
theorem clean_rejects_chunked_then_identity : h1MultiTeChunkedGate [true, false] = false := rfl

theorem spec_satisfiable : ∃ fn, H1MultiTeChunkedSafe fn :=
  ⟨h1MultiTeChunkedGate, h1MultiTeChunkedGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H02
