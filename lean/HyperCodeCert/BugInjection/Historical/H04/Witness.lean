/-
  HyperCodeCert.BugInjection.Historical.H04.Witness — CVE-2021-32715 / GHSA-f3pg-qwvg-p99c
  Reverts strict `from_digits` in hyper/src/headers.rs to `u64::from_str` accepting leading `+` (0x2B).
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H04

open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling

/-- Reverted H04 parser: strips a leading `+` (0x2B) just like Rust `u64::from_str`. -/
def buggyParseContentLength : List Nat → Option Nat
  | [] => none
  | b :: rest =>
    if decide (b = 43) then
      parseContentLengthDigits rest
    else
      parseContentLengthDigits (b :: rest)

/-- Concrete witness: `"+5"` (`[0x2B, 0x35]`). -/
def witnessPlusFive : List Nat := [43, 53]

theorem buggy_accepts_plus_five :
    buggyParseContentLength witnessPlusFive = some 5 := rfl

theorem witness_not_all_digits : ¬ allAsciiDigits witnessPlusFive := by
  intro h
  exact Nat.not_lt_of_ge h.1.1 (by decide)

end HyperCodeCert.BugInjection.Historical.H04
