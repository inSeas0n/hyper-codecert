/-
  HyperCodeCert.BugInjection.Historical.H02.Disproof — Reverted H02 Violates Tier-1 Spec (CVE-2021-21299)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H02.Witness

namespace HyperCodeCert.BugInjection.Historical.H02

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ H1MultiTeChunkedSafe buggyH1MultiTeChunkedGate := by
  intro hSafe
  have hRej := (hSafe witnessMultiTe).2.1 (fun h => nomatch h) witness_not_ends_chunked
  rw [buggy_accepts_nonfinal_chunked] at hRej
  exact Bool.noConfusion hRej

end HyperCodeCert.BugInjection.Historical.H02
