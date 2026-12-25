/-
  HyperCodeCert.BugInjection.Historical.H03.NonVacuity — Clean Model Non-Vacuity (CVE-2021-32714)
-/
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H03

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling

theorem clean_accepts_ff : chunkHexStep 15 15 = some 255 := rfl
theorem clean_rejects_u64_wrap : chunkHexStep 1152921504606846976 0 = none := rfl

theorem spec_satisfiable : ∃ fn, ChunkHexStepSafe fn :=
  ⟨chunkHexStep, chunkHexStep_safe⟩

end HyperCodeCert.BugInjection.Historical.H03
