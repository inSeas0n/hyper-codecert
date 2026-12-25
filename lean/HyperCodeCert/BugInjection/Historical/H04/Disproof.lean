/-
  HyperCodeCert.BugInjection.Historical.H04.Disproof — Reverted H04 Violates Tier-1 Spec (CVE-2021-32715)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H04.Witness

namespace HyperCodeCert.BugInjection.Historical.H04

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ ContentLengthDigitsSafe buggyParseContentLength := by
  intro hSafe
  have hNone := (hSafe witnessPlusFive).1 (Or.inr (Or.inl witness_not_all_digits))
  rw [buggy_accepts_plus_five] at hNone
  exact nomatch hNone

end HyperCodeCert.BugInjection.Historical.H04
