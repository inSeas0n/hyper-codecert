/-
  Challenge — Palomar Mirror of Headline Slot Theorems, Compositional Safety & 12 CVE Disproofs
  Contains 44 anonymous `example` restatements and 57 `#guard_msgs (whitespace := lax) in #print axioms`
  axiom-ceiling pins confirming every headline theorem stays strictly <= {propext}
  (41 zero-axiom `[]`, 16 `[propext]`, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import HyperCodeCert

open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.ByteSec
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
open HyperCodeCert.Spec.VectorSchema
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety
open HyperCodeCert.Proofs.Compositional
open HyperCodeCert.BugInjection

/-! ### Part 1: 12 Patched Hyperium Core Headline Soundness Mirrors (`hyper v1.13.1`, `h2 v0.4.21`, `http v1.6.0`) -/

example : H1ServerDualFramingSafe h1ServerDualFraming := h1ServerDualFraming_safe
example : H1ClientGetUnknownBodySafe h1ClientEmitChunked := h1ClientEmitChunked_safe
example : ∀ s, Reachable h1ConnCleanSys s → h1ConnSafeInv s := h1ConnCleanSys_safe
example : H1MultiTeChunkedSafe h1MultiTeChunkedGate := h1MultiTeChunkedGate_safe
example : ChunkHexStepSafe chunkHexStep := chunkHexStep_safe
example : ContentLengthDigitsSafe parseContentLengthDigits := parseContentLengthDigits_safe
example : HeaderValueBytesSafe headerValueBytesGate := headerValueBytesGate_safe
example : H1HeaderIndicesInitSafe h1HeaderIndicesInitGate := h1HeaderIndicesInitGate_safe
example : H2EmptyDataGateSafe h2EmptyDataGate := h2EmptyDataGate_safe
example : ∀ maxEmpty s, Reachable (h2EmptyDataCleanSys maxEmpty) s → h2EmptyDataSafeInv s :=
  h2EmptyDataCleanSys_safe
example : H2ContinuationFloodSafe h2ContinuationFloodGate := h2ContinuationFloodGate_safe
example : ∀ maxCont s, Reachable (h2ContinuationCleanSys maxCont) s → h2ContinuationSafeInv s :=
  h2ContinuationCleanSys_safe
example : H2LocalErrorResetCapSafe h2LocalErrorResetGate := h2LocalErrorResetGate_safe
example : ∀ maxResets s, Reachable (h2ResetBudgetCleanSys maxResets) s → h2ResetBudgetSafeInv s :=
  h2ResetBudgetCleanSys_safe
example : H2RemotePendingResetSafe h2RemotePendingResetGate := h2RemotePendingResetGate_safe
example : ∀ maxC maxP s, Reachable (h2StreamReclaimCleanSys maxC maxP) s → h2StreamReclaimSafeInv s :=
  h2StreamReclaimCleanSys_safe
example : HeaderMapReserveSafe headerMapTryReserve := headerMapTryReserve_safe
example : HeaderMapDrainLinearSafe headerMapDrainLinearGate := headerMapDrainLinearGate_safe
example : ∀ n s, Reachable (headerMapDrainCleanSys n) s → HeaderMapDrainInvariant s.doubleDropped :=
  headerMapDrainCleanSys_safe

/-! ### Part 2: ConstellationCore v1.5.0 Integration (6 Pillars) & Compositional Mirrors -/

example (h : H2FrameHeader)
    (hLen : h.payloadLen < H2_POW24) (hType : h.frameType < 256)
    (hFlags : h.flags < 256) (hSid : h.streamId < H2_POW31) :
    decodeH2FrameHeader (encodeH2FrameHeader h) = some h :=
  decodeH2FrameHeader_encode_roundtrip h hLen hType hFlags hSid

example (declared actual maxFrame : Nat) (h : h2FrameSizeValid declared actual maxFrame = true) :
    actual ≤ declared ∧ declared ≤ maxFrame ∧ actual ≤ maxFrame :=
  h2FrameSizeValid_sound declared actual maxFrame h

example (acc digit v : Nat) (h : chunkHexStep acc digit = some v) :
    v = acc * 16 + digit ∧ v ≤ U64_MAX ∧ v % 18446744073709551616 = v :=
  chunkHexStep_no_wraparound acc digit v h

example (allowOpaque : Bool) (pfx sfx : List Nat) :
    headerValueBytesGate allowOpaque (pfx ++ [13, 10] ++ sfx) = false :=
  headerValueBytesGate_rejects_crlf_smuggling allowOpaque pfx sfx

example (curLen additional wordBound : Nat) (h : HEADERMAP_MAX_USABLE < curLen + additional) :
    headerMapTryReserve curLen additional wordBound = none :=
  headerMapTryReserve_rejects_above_max_usable curLen additional wordBound h

example : allGoldenVectors.length = 156 := allGoldenVectors_length

/-! ### Part 3: 12 Historical CVE/GHSA Reversion Disproofs & Operational TransSys Counterexamples -/

example : ¬ H1ServerDualFramingSafe Historical.H01.buggyH1ServerDualFraming := Historical.H01.buggy_not_safe
example : ¬ H1ClientGetUnknownBodySafe Historical.H01.buggyH1ClientEmitChunked := Historical.H01.buggy_get_not_safe
example : ¬ (∀ s, Reachable Historical.H01.h1ConnRevertedSys s → h1ConnSafeInv s) :=
  Historical.H01.buggy_transsys_not_safe
example : ¬ H1MultiTeChunkedSafe Historical.H02.buggyH1MultiTeChunkedGate := Historical.H02.buggy_not_safe
example : ¬ ChunkHexStepSafe Historical.H03.buggyChunkHexStep := Historical.H03.buggy_not_safe
example : ¬ ContentLengthDigitsSafe Historical.H04.buggyParseContentLength := Historical.H04.buggy_not_safe
example : ¬ HeaderValueBytesSafe Historical.H05.buggyHeaderValueBytesGate := Historical.H05.buggy_not_safe
example : ¬ H1HeaderIndicesInitSafe Historical.H06.buggyH1HeaderIndicesInitGate := Historical.H06.buggy_not_safe
example : ¬ H2EmptyDataGateSafe Historical.H07.buggyH2EmptyDataGate := Historical.H07.buggy_not_safe
example : ¬ (∀ s, Reachable (Historical.H07.h2EmptyDataRevertedSys 0) s → h2EmptyDataSafeInv s) :=
  Historical.H07.buggy_transsys_not_safe
example : ¬ H2ContinuationFloodSafe Historical.H08.buggyH2ContinuationFloodGate := Historical.H08.buggy_not_safe
example : ¬ (∀ s, Reachable (Historical.H08.h2ContinuationRevertedSys 0) s → h2ContinuationSafeInv s) :=
  Historical.H08.buggy_transsys_not_safe
example : ¬ H2LocalErrorResetCapSafe Historical.H09.buggyH2LocalErrorResetGate := Historical.H09.buggy_not_safe
example : ¬ (∀ s, Reachable (Historical.H09.h2ResetBudgetRevertedSys 0) s → h2ResetBudgetSafeInv s) :=
  Historical.H09.buggy_transsys_not_safe
example : ¬ H2RemotePendingResetSafe Historical.H10.buggyH2RemotePendingResetGate := Historical.H10.buggy_not_safe
example : ¬ (∀ s, Reachable (Historical.H10.h2StreamReclaimRevertedSys 1 0) s → h2StreamReclaimSafeInv s) :=
  Historical.H10.buggy_transsys_not_safe
example : ¬ HeaderMapReserveSafe Historical.H11.buggyHeaderMapTryReserve := Historical.H11.buggy_not_safe
example : ¬ HeaderMapDrainLinearSafe Historical.H12.buggyHeaderMapDrainLinearGate := Historical.H12.buggy_not_safe
example : ¬ (∀ s, Reachable (Historical.H12.headerMapDrainRevertedSys 2) s → HeaderMapDrainInvariant s.doubleDropped) :=
  Historical.H12.buggy_transsys_not_safe

/-! ### Part 4: Palomar `#guard_msgs` Axiom-Ceiling Pins (57 total: 41 `[]`, 16 `[propext]`) -/

/-- info: 'HyperCodeCert.Proofs.Compositional.hyper_all_twelve_tier1_specs_hold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.Compositional.hyper_all_twelve_tier1_specs_hold

/-- info: 'HyperCodeCert.Proofs.Compositional.hyper_joint_reachability_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.Compositional.hyper_joint_reachability_safe

/-- info: 'HyperCodeCert.Proofs.Compositional.hyper_h1_h2_http_pipeline_composition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.Compositional.hyper_h1_h2_http_pipeline_composition

/-- info: 'HyperCodeCert.Proofs.Compositional.hyper_wire_frame_and_json_crlf_hygiene' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.Compositional.hyper_wire_frame_and_json_crlf_hygiene

/-- info: 'HyperCodeCert.Proofs.Compositional.hyper_pairwise_vector_integrity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.Compositional.hyper_pairwise_vector_integrity

/-- info: 'HyperCodeCert.BugInjection.all_twelve_reversions_disproved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.all_twelve_reversions_disproved

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ServerDualFraming_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ServerDualFraming_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ServerDualFraming_clTeExclusive_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ServerDualFraming_clTeExclusive_bridge

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ClientEmitChunked_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ClientEmitChunked_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ConnCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1ConnCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1MultiTeChunkedGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1MultiTeChunkedGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.chunkHexStep_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.chunkHexStep_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.chunkHexStep_no_wraparound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.chunkHexStep_no_wraparound

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.parseContentLengthDigits_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.parseContentLengthDigits_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.parseContentLengthDigits_rejects_plus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.parseContentLengthDigits_rejects_plus

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.headerValueBytesGate_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.headerValueBytesGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.headerValueBytesGate_rejects_crlf_smuggling' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.headerValueBytesGate_rejects_crlf_smuggling

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1HeaderIndicesInitGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.h1HeaderIndicesInitGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotAH1FramingSmuggling.checkHeaderSpansBatch_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotAH1FramingSmuggling.checkHeaderSpansBatch_sound

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.encodeH2FrameHeader_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.encodeH2FrameHeader_length

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.decodeH2FrameHeader_encode_roundtrip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.decodeH2FrameHeader_encode_roundtrip

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2FrameSizeValid_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2FrameSizeValid_sound

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2EmptyDataGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2EmptyDataGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2EmptyDataCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2EmptyDataCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.calcMaxContinuationFrames_ge_five' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.calcMaxContinuationFrames_ge_five

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ContinuationFloodGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ContinuationFloodGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ContinuationCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ContinuationCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2LocalErrorResetGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2LocalErrorResetGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ResetBudgetCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2ResetBudgetCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2RemotePendingResetGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2RemotePendingResetGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamReclaimCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamReclaimCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamIdsStrictlyIncreasing_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim.h2StreamIdsStrictlyIncreasing_sound

/-- info: 'HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapTryReserve_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapTryReserve_safe

/-- info: 'HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapTryReserve_rejects_above_max_usable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapTryReserve_rejects_above_max_usable

/-- info: 'HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapDrainLinearGate_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapDrainLinearGate_safe

/-- info: 'HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapDrainCleanSys_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.headerMapDrainCleanSys_safe

/-- info: 'HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.drainedSlotsDistinct_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety.drainedSlotsDistinct_sound

/-- info: 'HyperCodeCert.Spec.VectorSchema.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.Spec.VectorSchema.allGoldenVectors_length

/-- info: 'HyperCodeCert.BugInjection.Historical.H01.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H01.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H01.buggy_get_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H01.buggy_get_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H01.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H01.buggy_transsys_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H02.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H02.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H03.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H03.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H04.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H04.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H05.buggy_not_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H05.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H06.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H06.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H07.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H07.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H07.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H07.buggy_transsys_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H08.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H08.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H08.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H08.buggy_transsys_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H09.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H09.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H09.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H09.buggy_transsys_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H10.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H10.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H10.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H10.buggy_transsys_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H11.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H11.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H12.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H12.buggy_not_safe

/-- info: 'HyperCodeCert.BugInjection.Historical.H12.buggy_transsys_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HyperCodeCert.BugInjection.Historical.H12.buggy_transsys_not_safe
