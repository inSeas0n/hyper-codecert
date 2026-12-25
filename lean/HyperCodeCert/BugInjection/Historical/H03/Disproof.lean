/-
  HyperCodeCert.BugInjection.Historical.H03.Disproof — Reverted H03 Violates Tier-1 Spec (CVE-2021-32714)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H03.Witness

namespace HyperCodeCert.BugInjection.Historical.H03

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ ChunkHexStepSafe buggyChunkHexStep := by
  intro hSafe
  have hNone := (hSafe witnessAcc 0).1 (Or.inr witness_overflows_u64)
  rw [buggy_wraps_to_zero] at hNone
  exact nomatch hNone

end HyperCodeCert.BugInjection.Historical.H03
