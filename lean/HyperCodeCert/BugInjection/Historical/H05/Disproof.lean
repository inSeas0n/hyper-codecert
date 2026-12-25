/-
  HyperCodeCert.BugInjection.Historical.H05.Disproof — Reverted H05 Violates Tier-1 Spec (CVE-2017-18587)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H05.Witness

namespace HyperCodeCert.BugInjection.Historical.H05

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ HeaderValueBytesSafe buggyHeaderValueBytesGate := by
  intro hSafe
  have hRej := (hSafe false witnessSplitBytes).1 witness_has_invalid_cr
  rw [buggy_accepts_crlf_split] at hRej
  exact Bool.noConfusion hRej

end HyperCodeCert.BugInjection.Historical.H05
