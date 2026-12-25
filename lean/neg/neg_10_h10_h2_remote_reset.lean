/- Negative Control 10 (H10 / CVE-2023-26964): MUST FAIL.
   Falsely claims clean `h2RemotePendingResetGate` permits pending-accept resets once `cur == max`. -/
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

theorem neg_10_h2_remote_reset_over_cap :
    h2RemotePendingResetGate true 4 4 = true := by decide
