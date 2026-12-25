/- Negative Control 07 (H07 / GHSA-q83h-524g-xf6h): MUST FAIL.
   Falsely claims clean `h2EmptyDataGate` accepts 101 charged empty DATA frames above the cap of 100. -/
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem neg_07_h2_empty_data_over_cap :
    h2EmptyDataGate 101 100 = true := by decide
