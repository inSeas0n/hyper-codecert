/- Negative Control 01 (H01 / CVE-2020-35863): MUST FAIL.
   Falsely claims clean `h1ServerDualFraming` allows keep-alive when both TE and CL are present. -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_01_dual_te_cl_keeps_alive :
    h1ServerDualFraming true true = (false, true) := by decide
