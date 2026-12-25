/-
  HyperCodeCert.BugInjection.Historical.H11.Witness — CVE-2020-25574 / GHSA-x7vr-c387-8w57
  Reverts `raw_cap > MAX_SIZE` check in http/src/header/map.rs allowing capacity > 32768 (or wrap to 0).
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.BugInjection.Historical.H11

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

/-- Reverted H11 allocator: omits the `rawCap <= 32768` ceiling and allocates `65536` when `raw > 32768`. -/
def buggyHeaderMapTryReserve (curLen additional wordBound : Nat) : Option Nat :=
  match headerMapTryReserve curLen additional wordBound with
  | some r => some r
  | none =>
    if Nat.ble (curLen + additional) wordBound then
      some 65536
    else
      some 0

theorem buggy_allocates_above_max_size :
    buggyHeaderMapTryReserve 0 25000 U64_MAX = some 65536 := rfl

theorem witness_exceeds_max_size : HEADERMAP_MAX_SIZE < (0 + 25000) + (0 + 25000) / 3 := by
  decide

end HyperCodeCert.BugInjection.Historical.H11
