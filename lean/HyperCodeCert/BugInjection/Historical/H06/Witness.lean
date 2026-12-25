/-
  HyperCodeCert.BugInjection.Historical.H06.Witness — GHSA-f67m-9j94-qv9j
  Reverts header-name `< 65536` / initialized prefix bounds check in hyper/src/proto/h1/role.rs.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.BugInjection.Historical.H06

open ConstellationCore.ByteSec
open HyperCodeCert.Spec

/-- Reverted H06 gate: omits the `nameLen < 65536` (`1 << 16`) guard in `record_header_indices`. -/
def buggyH1HeaderIndicesInitGate (headersLen slotCap nameStart nameLen bufLen : Nat) : Bool :=
  Nat.ble headersLen slotCap && sliceInBounds nameStart nameLen bufLen

theorem buggy_accepts_oversized_header_name :
    buggyH1HeaderIndicesInitGate 1 10 18 65536 70000 = true := rfl

end HyperCodeCert.BugInjection.Historical.H06
