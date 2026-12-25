/-
  HyperCodeCert.BugInjection.Historical.H05.Witness — CVE-2017-18587 / GHSA-q89x-f52w-6hj2
  Reverts CR/LF rejection in http/src/header/value.rs permitting HTTP header splitting.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H05

open ConstellationCore.CertComb
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling

/-- Reverted H05 validator: permits CR (`13`) and LF (`10`) inside header values. -/
def buggyHeaderByteValid (allowOpaque : Bool) (b : Nat) : Bool :=
  isHeaderValueByteValid allowOpaque b || decide (b = 13) || decide (b = 10)

def buggyHeaderValueBytesGate (allowOpaque : Bool) (bs : List Nat) : Bool :=
  checkAll (buggyHeaderByteValid allowOpaque) bs

/-- Concrete splitting witness: `"ok\r\nX: 1"`. -/
def witnessSplitBytes : List Nat := [111, 107, 13, 10, 88, 58, 32, 49]

theorem buggy_accepts_crlf_split :
    buggyHeaderValueBytesGate false witnessSplitBytes = true := rfl

theorem witness_has_invalid_cr : ¬ allValidHeaderBytes false witnessSplitBytes := by
  intro h
  have hcr : validHeaderByte false 13 := h.2.2.1
  cases hcr with
  | inl h9 => exact nomatch h9
  | inr hrest =>
    cases hrest with
    | inl hvis => exact Nat.not_lt_of_ge hvis.1 (by decide)
    | inr hop => exact Bool.noConfusion hop.1

end HyperCodeCert.BugInjection.Historical.H05
