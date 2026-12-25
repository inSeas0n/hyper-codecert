/- Negative Control 02 (H02 / CVE-2021-21299): MUST FAIL.
   Falsely claims clean `h1MultiTeChunkedGate` accepts `Transfer-Encoding: chunked` followed by `identity`. -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_02_multi_te_nonfinal_chunked :
    h1MultiTeChunkedGate [true, false] = true := by decide
