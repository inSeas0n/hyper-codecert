/- Negative Control 08 (H08 / GHSA-q6cp-qfwq-4gcv): MUST FAIL.
   Falsely claims clean `h2ContinuationFloodGate` permits a 6th non-final CONTINUATION frame when `maxCont = 5`. -/
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem neg_08_h2_continuation_over_cap :
    h2ContinuationFloodGate false 5 5 = true := by decide
