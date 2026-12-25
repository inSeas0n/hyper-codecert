/-
  HyperCodeCert.BugInjection.All — Master Re-Export & Joint Disproof Conjunction (H01-H12)
  Re-exported by root `HyperCodeCert.lean` so `leanexport` resolves all 12 disproofs in one pass.
-/
import HyperCodeCert.BugInjection.Historical.H01.Witness
import HyperCodeCert.BugInjection.Historical.H01.NonVacuity
import HyperCodeCert.BugInjection.Historical.H01.Disproof
import HyperCodeCert.BugInjection.Historical.H02.Witness
import HyperCodeCert.BugInjection.Historical.H02.NonVacuity
import HyperCodeCert.BugInjection.Historical.H02.Disproof
import HyperCodeCert.BugInjection.Historical.H03.Witness
import HyperCodeCert.BugInjection.Historical.H03.NonVacuity
import HyperCodeCert.BugInjection.Historical.H03.Disproof
import HyperCodeCert.BugInjection.Historical.H04.Witness
import HyperCodeCert.BugInjection.Historical.H04.NonVacuity
import HyperCodeCert.BugInjection.Historical.H04.Disproof
import HyperCodeCert.BugInjection.Historical.H05.Witness
import HyperCodeCert.BugInjection.Historical.H05.NonVacuity
import HyperCodeCert.BugInjection.Historical.H05.Disproof
import HyperCodeCert.BugInjection.Historical.H06.Witness
import HyperCodeCert.BugInjection.Historical.H06.NonVacuity
import HyperCodeCert.BugInjection.Historical.H06.Disproof
import HyperCodeCert.BugInjection.Historical.H07.Witness
import HyperCodeCert.BugInjection.Historical.H07.NonVacuity
import HyperCodeCert.BugInjection.Historical.H07.Disproof
import HyperCodeCert.BugInjection.Historical.H08.Witness
import HyperCodeCert.BugInjection.Historical.H08.NonVacuity
import HyperCodeCert.BugInjection.Historical.H08.Disproof
import HyperCodeCert.BugInjection.Historical.H09.Witness
import HyperCodeCert.BugInjection.Historical.H09.NonVacuity
import HyperCodeCert.BugInjection.Historical.H09.Disproof
import HyperCodeCert.BugInjection.Historical.H10.Witness
import HyperCodeCert.BugInjection.Historical.H10.NonVacuity
import HyperCodeCert.BugInjection.Historical.H10.Disproof
import HyperCodeCert.BugInjection.Historical.H11.Witness
import HyperCodeCert.BugInjection.Historical.H11.NonVacuity
import HyperCodeCert.BugInjection.Historical.H11.Disproof
import HyperCodeCert.BugInjection.Historical.H12.Witness
import HyperCodeCert.BugInjection.Historical.H12.NonVacuity
import HyperCodeCert.BugInjection.Historical.H12.Disproof

namespace HyperCodeCert.BugInjection

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

/-- Joint non-vacuity disproof across all 12 verified historical Hyperium advisories `H01`-`H12`,
    including all 6 operational `Protocol.TransSys` counterexample disproofs. -/
theorem all_twelve_reversions_disproved :
    (¬ H1ServerDualFramingSafe Historical.H01.buggyH1ServerDualFraming) ∧
    (¬ H1ClientGetUnknownBodySafe Historical.H01.buggyH1ClientEmitChunked) ∧
    (¬ (∀ s, Reachable Historical.H01.h1ConnRevertedSys s → h1ConnSafeInv s)) ∧
    (¬ H1MultiTeChunkedSafe Historical.H02.buggyH1MultiTeChunkedGate) ∧
    (¬ ChunkHexStepSafe Historical.H03.buggyChunkHexStep) ∧
    (¬ ContentLengthDigitsSafe Historical.H04.buggyParseContentLength) ∧
    (¬ HeaderValueBytesSafe Historical.H05.buggyHeaderValueBytesGate) ∧
    (¬ H1HeaderIndicesInitSafe Historical.H06.buggyH1HeaderIndicesInitGate) ∧
    (¬ H2EmptyDataGateSafe Historical.H07.buggyH2EmptyDataGate) ∧
    (¬ (∀ s, Reachable (Historical.H07.h2EmptyDataRevertedSys 0) s → h2EmptyDataSafeInv s)) ∧
    (¬ H2ContinuationFloodSafe Historical.H08.buggyH2ContinuationFloodGate) ∧
    (¬ (∀ s, Reachable (Historical.H08.h2ContinuationRevertedSys 0) s → h2ContinuationSafeInv s)) ∧
    (¬ H2LocalErrorResetCapSafe Historical.H09.buggyH2LocalErrorResetGate) ∧
    (¬ (∀ s, Reachable (Historical.H09.h2ResetBudgetRevertedSys 0) s → h2ResetBudgetSafeInv s)) ∧
    (¬ H2RemotePendingResetSafe Historical.H10.buggyH2RemotePendingResetGate) ∧
    (¬ (∀ s, Reachable (Historical.H10.h2StreamReclaimRevertedSys 1 0) s → h2StreamReclaimSafeInv s)) ∧
    (¬ HeaderMapReserveSafe Historical.H11.buggyHeaderMapTryReserve) ∧
    (¬ HeaderMapDrainLinearSafe Historical.H12.buggyHeaderMapDrainLinearGate) ∧
    (¬ (∀ s, Reachable (Historical.H12.headerMapDrainRevertedSys 2) s → HeaderMapDrainInvariant s.doubleDropped)) :=
  ⟨Historical.H01.buggy_not_safe,
   Historical.H01.buggy_get_not_safe,
   Historical.H01.buggy_transsys_not_safe,
   Historical.H02.buggy_not_safe,
   Historical.H03.buggy_not_safe,
   Historical.H04.buggy_not_safe,
   Historical.H05.buggy_not_safe,
   Historical.H06.buggy_not_safe,
   Historical.H07.buggy_not_safe,
   Historical.H07.buggy_transsys_not_safe,
   Historical.H08.buggy_not_safe,
   Historical.H08.buggy_transsys_not_safe,
   Historical.H09.buggy_not_safe,
   Historical.H09.buggy_transsys_not_safe,
   Historical.H10.buggy_not_safe,
   Historical.H10.buggy_transsys_not_safe,
   Historical.H11.buggy_not_safe,
   Historical.H12.buggy_not_safe,
   Historical.H12.buggy_transsys_not_safe⟩

end HyperCodeCert.BugInjection
