/-
  HyperCodeCert.BugInjection.Historical.H10.NonVacuity — Clean Model Non-Vacuity (CVE-2023-26964)
-/
import HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H10

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim

theorem clean_allows_below_cap : h2RemotePendingResetGate true 3 4 = true := rfl
theorem clean_denies_at_cap : h2RemotePendingResetGate true 4 4 = false := rfl

theorem spec_satisfiable : ∃ fn, H2RemotePendingResetSafe fn :=
  ⟨h2RemotePendingResetGate, h2RemotePendingResetGate_safe⟩

end HyperCodeCert.BugInjection.Historical.H10
