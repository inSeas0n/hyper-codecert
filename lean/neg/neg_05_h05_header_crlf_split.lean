/- Negative Control 05 (H05 / CVE-2017-18587): MUST FAIL.
   Falsely claims clean `headerValueBytesGate` accepts embedded CRLF bytes (`"ok\r\nX: 1"`). -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_05_header_value_allows_crlf :
    headerValueBytesGate true [111, 107, 13, 10, 88, 58, 32, 49] = true := by decide
