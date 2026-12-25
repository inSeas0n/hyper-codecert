/- Negative Control 09 (H09 / GHSA-8r5v-vm4m-4g25): MUST FAIL.
   Falsely claims clean `h2LocalErrorResetGate` permits another local reset once `curResets == maxResets`. -/
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem neg_09_h2_local_reset_over_cap :
    h2LocalErrorResetGate 4 4 = true := by decide
