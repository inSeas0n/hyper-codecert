/- Negative Control 12 (H12 / CVE-2019-25009): MUST FAIL.
   Falsely claims clean `headerMapDrainLinearGate` accepts non-zero post-drain `entries.len`. -/
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

theorem neg_12_headermap_drain_nonzero_entries :
    headerMapDrainLinearGate 2 1 2 = true := by decide
