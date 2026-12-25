/- Negative Control 11 (H11 / CVE-2020-25574): MUST FAIL.
   Falsely claims clean `headerMapTryReserve` succeeds when reserving 24577 entries (`rawCap > 32768`). -/
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
open HyperCodeCert.Spec

theorem neg_11_headermap_reserve_over_max :
    headerMapTryReserve 0 24577 U64_MAX = some 65536 := by decide
