/-
  HyperCodeCert.BugInjection.Historical.H11.Disproof — Reverted H11 Violates Tier-1 Spec (CVE-2020-25574)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H11.Witness

namespace HyperCodeCert.BugInjection.Historical.H11

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ HeaderMapReserveSafe buggyHeaderMapTryReserve := by
  intro hSafe
  have hNone := (hSafe 0 25000 U64_MAX).2.1 (Or.inr witness_exceeds_max_size)
  rw [buggy_allocates_above_max_size] at hNone
  exact nomatch hNone

end HyperCodeCert.BugInjection.Historical.H11
