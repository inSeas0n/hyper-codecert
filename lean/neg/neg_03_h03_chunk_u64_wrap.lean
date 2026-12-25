/- Negative Control 03 (H03 / CVE-2021-32714): MUST FAIL.
   Falsely claims clean `chunkHexStep` wraps `0x1000000000000000 * 16` to `some 0`. -/
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem neg_03_chunk_hex_wraps_u64 :
    chunkHexStep 1152921504606846976 0 = some 0 := by decide
