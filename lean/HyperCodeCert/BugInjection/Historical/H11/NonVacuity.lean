/-
  HyperCodeCert.BugInjection.Historical.H11.NonVacuity — Clean Model Non-Vacuity (CVE-2020-25574)
-/
import HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.BugInjection.Historical.H11

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
open HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

theorem clean_accepts_max_usable : headerMapTryReserve 0 24576 U64_MAX = some 32768 := rfl
theorem clean_rejects_24577 : headerMapTryReserve 0 24577 U64_MAX = none := rfl

theorem spec_satisfiable : ∃ fn, HeaderMapReserveSafe fn :=
  ⟨headerMapTryReserve, headerMapTryReserve_safe⟩

end HyperCodeCert.BugInjection.Historical.H11
