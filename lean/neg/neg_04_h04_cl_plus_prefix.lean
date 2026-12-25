/- Negative Control 04 (H04 / CVE-2021-32715): MUST FAIL.
   Falsely claims clean `parseContentLengthDigits` accepts leading `+` (`"+5"`). -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_04_cl_accepts_leading_plus :
    parseContentLengthDigits [43, 53] = some 5 := by decide
