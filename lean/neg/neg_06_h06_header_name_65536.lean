/- Negative Control 06 (H06 / GHSA-f67m-9j94-qv9j): MUST FAIL.
   Falsely claims clean `h1HeaderIndicesInitGate` accepts a 65536-byte header name. -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_06_header_indices_allows_65536 :
    h1HeaderIndicesInitGate 1 10 18 65536 70000 = true := by decide
