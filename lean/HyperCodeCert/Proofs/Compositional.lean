/-
  HyperCodeCert.Proofs.Compositional — Joint Cross-Crate Capstone Composition Theorems
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.VectorSchema
import HyperCodeCert.Proofs.SlotAH1FramingSmuggling
import HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim
import HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.Proofs.Compositional

open ConstellationCore
open ConstellationCore.ByteSec
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety
open HyperCodeCert.Spec.VectorSchema
open HyperCodeCert.Proofs.SlotAH1FramingSmuggling
open HyperCodeCert.Proofs.SlotBH2FrameFloodReclaim
open HyperCodeCert.Proofs.SlotCHttpHeaderMapSafety

/-- Master Tier-1 specification conjunction across all 12 verified Hyperium historical advisories
    `H01`-`H12` (`hyper v1.13.1`, `h2 v0.4.21`, `http v1.6.0`). -/
theorem hyper_all_twelve_tier1_specs_hold :
    H1ServerDualFramingSafe h1ServerDualFraming ∧
    H1ClientGetUnknownBodySafe h1ClientEmitChunked ∧
    H1MultiTeChunkedSafe h1MultiTeChunkedGate ∧
    ChunkHexStepSafe chunkHexStep ∧
    ContentLengthDigitsSafe parseContentLengthDigits ∧
    HeaderValueBytesSafe headerValueBytesGate ∧
    H1HeaderIndicesInitSafe h1HeaderIndicesInitGate ∧
    H2EmptyDataGateSafe h2EmptyDataGate ∧
    H2ContinuationFloodSafe h2ContinuationFloodGate ∧
    H2LocalErrorResetCapSafe h2LocalErrorResetGate ∧
    H2RemotePendingResetSafe h2RemotePendingResetGate ∧
    HeaderMapReserveSafe headerMapTryReserve ∧
    HeaderMapDrainLinearSafe headerMapDrainLinearGate :=
  ⟨h1ServerDualFraming_safe,
   h1ClientEmitChunked_safe,
   h1MultiTeChunkedGate_safe,
   chunkHexStep_safe,
   parseContentLengthDigits_safe,
   headerValueBytesGate_safe,
   h1HeaderIndicesInitGate_safe,
   h2EmptyDataGate_safe,
   h2ContinuationFloodGate_safe,
   h2LocalErrorResetGate_safe,
   h2RemotePendingResetGate_safe,
   headerMapTryReserve_safe,
   headerMapDrainLinearGate_safe⟩

/-- Universally quantified joint operational reachability safety across all 6 `ConstellationCore.Protocol.TransSys`
    machines (`H01c` H1 connection desync, `H07b` H2 empty-DATA flood, `H08b` H2 CONTINUATION flood,
    `H09b` H2 local error-reset budget, `H10b` H2 pending-reset reclamation, `H12b` HeaderMap drain). -/
theorem hyper_joint_reachability_safe
    (maxEmpty maxCont maxLocalResets maxConcurrent maxPendingResets drainN : Nat)
    (s1 : H1ConnState) (hs1 : Reachable h1ConnCleanSys s1)
    (s7 : H2EmptyDataState) (hs7 : Reachable (h2EmptyDataCleanSys maxEmpty) s7)
    (s8 : H2ContinuationState) (hs8 : Reachable (h2ContinuationCleanSys maxCont) s8)
    (s9 : H2ResetBudgetState) (hs9 : Reachable (h2ResetBudgetCleanSys maxLocalResets) s9)
    (s10 : H2StreamReclaimState) (hs10 : Reachable (h2StreamReclaimCleanSys maxConcurrent maxPendingResets) s10)
    (s12 : HeaderMapDrainState) (hs12 : Reachable (headerMapDrainCleanSys drainN) s12) :
    h1ConnSafeInv s1 ∧
    h2EmptyDataSafeInv s7 ∧
    h2ContinuationSafeInv s8 ∧
    h2ResetBudgetSafeInv s9 ∧
    h2StreamReclaimSafeInv s10 ∧
    HeaderMapDrainInvariant s12.doubleDropped :=
  ⟨h1ConnCleanSys_safe s1 hs1,
   h2EmptyDataCleanSys_safe maxEmpty s7 hs7,
   h2ContinuationCleanSys_safe maxCont s8 hs8,
   h2ResetBudgetCleanSys_safe maxLocalResets s9 hs9,
   h2StreamReclaimCleanSys_safe maxConcurrent maxPendingResets s10 hs10,
   headerMapDrainCleanSys_safe drainN s12 hs12⟩

/-- End-to-end cross-crate pipeline composition: valid HTTP/1.1 framing, checked chunk length,
    valid `HeaderValue` bytes, bounded `HeaderMap` reservation, and bounded HTTP/2 framing. -/
theorem hyper_h1_h2_http_pipeline_composition
    (acc digit curLen additional wordBound rawCap declared actual maxFrame : Nat)
    (allowOpaque : Bool) (hdrBytes : List Nat)
    (hChunk : chunkHexStep acc digit = some (acc * 16 + digit))
    (hHdr : headerValueBytesGate allowOpaque hdrBytes = true)
    (hRes : headerMapTryReserve curLen additional wordBound = some rawCap)
    (hFrame : h2FrameSizeValid declared actual maxFrame = true) :
    acc * 16 + digit ≤ U64_MAX ∧
    noCrLfInject hdrBytes = true ∧
    rawCap ≤ HEADERMAP_MAX_SIZE ∧
    curLen + additional ≤ rawCap - rawCap / 4 ∧
    actual ≤ declared ∧ declared ≤ maxFrame := by
  have h1 := chunkHexStep_no_wraparound acc digit (acc * 16 + digit) hChunk
  have h2 := headerValueBytesGate_implies_noCrLf allowOpaque hdrBytes hHdr
  have h3 := (headerMapTryReserve_safe curLen additional wordBound).1 rawCap hRes
  have h4 := h2FrameSizeValid_sound declared actual maxFrame hFrame
  exact ⟨h1.2.1, h2.2, h3.2.1, h3.2.2.2, h4.1, h4.2.1⟩

/-- Wire-framing and JSON serialization CRLF hygiene composition via `ConstellationCore.WireJson`
    and `ConstellationCore.ByteSec`. -/
theorem hyper_wire_frame_and_json_crlf_hygiene
    (h : H2FrameHeader)
    (hLen : h.payloadLen < H2_POW24)
    (hType : h.frameType < 256)
    (hFlags : h.flags < 256)
    (hSid : h.streamId < H2_POW31)
    (cs : List Char)
    (pfx sfx : List Nat) :
    (encodeH2FrameHeader h).length = 9 ∧
    decodeH2FrameHeader (encodeH2FrameHeader h) = some h ∧
    noRawCrLfChars (escapeJsonChars cs) = true ∧
    headerSanitized (pfx ++ 13 :: 10 :: sfx) = false :=
  ⟨encodeH2FrameHeader_length h,
   decodeH2FrameHeader_encode_roundtrip h hLen hType hFlags hSid,
   escapeJsonChars_noRawCrLf cs,
   headerSanitized_rejects_smuggling pfx sfx⟩

/-- Pairwise header-span, stream-ID, drained-slot, and 156-vector integrity composition
    (`ConstellationCore.PairwiseWitness` + `VectorSchema`). -/
theorem hyper_pairwise_vector_integrity
    (bufLen : Nat) (spans : List (Nat × Nat)) (ids slots : List Nat)
    (hSpans : checkHeaderSpansBatch bufLen spans = true)
    (hIds : h2StreamIdsStrictlyIncreasing ids = true)
    (hSlots : drainedSlotsDistinct slots = true) :
    (∀ i (hi : i < spans.length),
      (spans[i]).2 < H1_MAX_HEADER_NAME_BOUND ∧ (spans[i]).1 + (spans[i]).2 ≤ bufLen) ∧
    (∀ i j (hi : i < ids.length) (hj : j < ids.length), i < j → ids[i] < ids[j]) ∧
    (∀ i j (hi : i < slots.length) (hj : j < slots.length), i < j → slots[i] ≠ slots[j]) ∧
    allGoldenVectors.length = 156 :=
  ⟨checkHeaderSpansBatch_sound bufLen spans hSpans,
   h2StreamIdsStrictlyIncreasing_sound ids hIds,
   drainedSlotsDistinct_sound slots hSlots,
   allGoldenVectors_length⟩

end HyperCodeCert.Proofs.Compositional
