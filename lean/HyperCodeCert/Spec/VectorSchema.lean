/-
  HyperCodeCert.Spec.VectorSchema — 156 Canonical Golden Parity Vectors (`>= 144`)
  Serialized deterministically via `ConstellationCore.WireJson` (0 Mathlib, 0 sorry, 0 axioms).
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SlotAH1FramingSmuggling
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
import HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

namespace HyperCodeCert.Spec.VectorSchema

open ConstellationCore.WireJson
open ConstellationCore.CertComb
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

/-- Single parity vector consumed directly by live `#![forbid(unsafe_code)]` Rust tests
    against `hyper v1.13.1`, `h2 v0.4.21`, and `http v1.6.0`. -/
structure GoldenVector where
  id : String
  caseId : String
  kind : String
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  flag : Bool
  bytes : List Nat
  expectedOk : Bool
  expectedOut : Nat
  deriving Repr, DecidableEq

/-- Helper constructing an H01 server dual-framing vector from `h1ServerDualFraming`. -/
def mkH01ServerVec (id : String) (hasTe hasCl : Bool) (teFirst : Nat) (clVal : Nat) : GoldenVector :=
  let res := h1ServerDualFraming hasTe hasCl
  let clStrippedBit := if res.1 then 1 else 0
  let keepAliveBit := if res.2 then 1 else 0
  {
    id := id
    caseId := "H01"
    kind := "h01_server_dual"
    a := if hasTe then 1 else 0
    b := if hasCl then 1 else 0
    c := teFirst
    d := clVal
    flag := hasTe && hasCl
    bytes := []
    expectedOk := true
    expectedOut := clStrippedBit * 2 + keepAliveBit
  }

/-- Helper constructing an H01 client unknown-body GET/POST framing vector from `h1ClientEmitChunked`. -/
def mkH01ClientVec (id : String) (methodCode : Nat) (isBodyless hasTe hasCl : Bool) : GoldenVector :=
  let emitChunked := h1ClientEmitChunked isBodyless hasTe hasCl
  {
    id := id
    caseId := "H01"
    kind := "h01_client_get"
    a := methodCode
    b := if isBodyless then 1 else 0
    c := if hasTe then 1 else 0
    d := if hasCl then 1 else 0
    flag := isBodyless
    bytes := []
    expectedOk := emitChunked
    expectedOut := if emitChunked then 1 else 0
  }

/-- H01 vectors (13): 7 server dual-framing + 6 client unknown-body GET/HEAD/CONNECT/POST/PUT/PATCH. -/
def vectorsH01 : List GoldenVector := [
  mkH01ServerVec "H01-01" false false 0 0,
  mkH01ServerVec "H01-02" false true 0 5,
  mkH01ServerVec "H01-03" true false 1 0,
  mkH01ServerVec "H01-04" true true 1 5,
  mkH01ServerVec "H01-05" true true 0 5,
  mkH01ServerVec "H01-06" true true 1 0,
  mkH01ServerVec "H01-07" true true 0 12,
  mkH01ClientVec "H01-08" 0 true false false,
  mkH01ClientVec "H01-09" 1 true false false,
  mkH01ClientVec "H01-10" 2 true false false,
  mkH01ClientVec "H01-11" 3 false false false,
  mkH01ClientVec "H01-12" 4 false false false,
  mkH01ClientVec "H01-13" 0 true true false
]

/-- Helper mapping TE code list (`1 = chunked`, `2 = gzip, chunked`, `0 = identity`, `3 = chunked, gzip`)
    to Bool list (`ends in chunked`) and computing `h1MultiTeChunkedGate`. -/
def teCodeIsChunked (code : Nat) : Bool :=
  decide (code = 1) || decide (code = 2)

def mkH02Vec (id : String) (codes : List Nat) : GoldenVector :=
  let ok := h1MultiTeChunkedGate (codes.map teCodeIsChunked)
  {
    id := id
    caseId := "H02"
    kind := "h02_multi_te"
    a := codes.length
    b := 0
    c := 0
    d := 0
    flag := ok
    bytes := codes
    expectedOk := ok
    expectedOut := if ok then 200 else 400
  }

/-- H02 vectors (13): empty, single, multi-TE, trailing non-chunked, comma-list final/non-final. -/
def vectorsH02 : List GoldenVector := [
  mkH02Vec "H02-01" [],
  mkH02Vec "H02-02" [1],
  mkH02Vec "H02-03" [0],
  mkH02Vec "H02-04" [1, 0],
  mkH02Vec "H02-05" [0, 1],
  mkH02Vec "H02-06" [1, 1],
  mkH02Vec "H02-07" [2],
  mkH02Vec "H02-08" [3],
  mkH02Vec "H02-09" [0, 0],
  mkH02Vec "H02-10" [1, 0, 0],
  mkH02Vec "H02-11" [0, 1, 0],
  mkH02Vec "H02-12" [0, 2],
  mkH02Vec "H02-13" [2, 3]
]

/-- Helper constructing an H03 chunked-hex vector from `parseChunkHexBytes`. -/
def mkH03Vec (id : String) (hexBytes : List Nat) : GoldenVector :=
  match parseChunkHexBytes hexBytes with
  | some n =>
    {
      id := id, caseId := "H03", kind := "h03_chunk_hex",
      a := hexBytes.length, b := 0, c := 0, d := 0, flag := true,
      bytes := hexBytes, expectedOk := true, expectedOut := n
    }
  | none =>
    {
      id := id, caseId := "H03", kind := "h03_chunk_hex",
      a := hexBytes.length, b := 0, c := 0, d := 0, flag := false,
      bytes := hexBytes, expectedOk := false, expectedOut := 0
    }

/-- H03 vectors (13): valid small/hex/u64::MAX, plus `2^64` wraparound & invalid hex rejections. -/
def vectorsH03 : List GoldenVector := [
  mkH03Vec "H03-01" [48],                                                  -- "0"
  mkH03Vec "H03-02" [49],                                                  -- "1"
  mkH03Vec "H03-03" [97],                                                  -- "a" (10)
  mkH03Vec "H03-04" [70, 70],                                              -- "FF" (255)
  mkH03Vec "H03-05" [49, 48, 48],                                          -- "100" (256)
  mkH03Vec "H03-06" [52, 48, 48],                                          -- "400" (1024)
  mkH03Vec "H03-07" [102, 102, 102, 102, 102, 102, 102, 102,
                     102, 102, 102, 102, 102, 102, 102, 102],              -- "ffffffffffffffff" (u64::MAX)
  mkH03Vec "H03-08" [49, 48, 48, 48, 48, 48, 48, 48, 48,
                     48, 48, 48, 48, 48, 48, 48, 48],                      -- "10000000000000000" (2^64 overflow!)
  mkH03Vec "H03-09" [49, 48, 48, 48, 48, 48, 48, 48, 48,
                     48, 48, 48, 48, 48, 48, 48, 49],                      -- "10000000000000001" (2^64+1)
  mkH03Vec "H03-10" [102, 102, 102, 102, 102, 102, 102, 102,
                     102, 102, 102, 102, 102, 102, 102, 102, 48],          -- "ffffffffffffffff0"
  mkH03Vec "H03-11" [103],                                                 -- "g"
  mkH03Vec "H03-12" [43, 49],                                              -- "+1"
  mkH03Vec "H03-13" [45, 49]                                               -- "-1"
]

/-- Helper constructing an H04 strict RFC 9110 `Content-Length` vector from `decodedLengthAccept`. -/
def mkH04Vec (id : String) (clBytes : List Nat) : GoldenVector :=
  match decodedLengthAccept clBytes with
  | some n =>
    {
      id := id, caseId := "H04", kind := "h04_cl_digits",
      a := clBytes.length, b := 0, c := 0, d := 0, flag := true,
      bytes := clBytes, expectedOk := true, expectedOut := n
    }
  | none =>
    {
      id := id, caseId := "H04", kind := "h04_cl_digits",
      a := clBytes.length, b := 0, c := 0, d := 0, flag := false,
      bytes := clBytes, expectedOk := false, expectedOut := 0
    }

/-- H04 vectors (13): valid decimal digits up to `u64::MAX - 2`, plus `+0`, `+5`, `-1`, non-digit, overflow. -/
def vectorsH04 : List GoldenVector := [
  mkH04Vec "H04-01" [48],                                                  -- "0"
  mkH04Vec "H04-02" [49],                                                  -- "1"
  mkH04Vec "H04-03" [52, 50],                                              -- "42"
  mkH04Vec "H04-04" [49, 48, 50, 52],                                      -- "1024"
  mkH04Vec "H04-05" [57, 57, 57, 57],                                      -- "9999"
  mkH04Vec "H04-06" [49, 56, 52, 52, 54, 55, 52, 52, 48, 55,
                     51, 55, 48, 57, 53, 53, 49, 54, 49, 51],              -- "18446744073709551613" (MAX_LEN)
  mkH04Vec "H04-07" [43, 48],                                              -- "+0" (CVE-2021-32715!)
  mkH04Vec "H04-08" [43, 53],                                              -- "+5" (CVE-2021-32715!)
  mkH04Vec "H04-09" [45, 49],                                              -- "-1"
  mkH04Vec "H04-10" [],                                                    -- ""
  mkH04Vec "H04-11" [53, 97],                                              -- "5a"
  mkH04Vec "H04-12" [49, 56, 52, 52, 54, 55, 52, 52, 48, 55,
                     51, 55, 48, 57, 53, 53, 49, 54, 49, 53],              -- "18446744073709551615" (u64::MAX > MAX_LEN)
  mkH04Vec "H04-13" [49, 56, 52, 52, 54, 55, 52, 52, 48, 55,
                     51, 55, 48, 57, 53, 53, 49, 54, 49, 54]               -- "18446744073709551616" (u64 overflow)
]

/-- Helper constructing an H05 `HeaderValue` CRLF/CTL validation vector from `headerValueBytesGate`. -/
def mkH05Vec (id : String) (allowOpaque : Bool) (bs : List Nat) : GoldenVector :=
  let ok := headerValueBytesGate allowOpaque bs
  {
    id := id, caseId := "H05", kind := "h05_hdr_val",
    a := bs.length, b := if allowOpaque then 1 else 0, c := 0, d := 0,
    flag := allowOpaque, bytes := bs, expectedOk := ok,
    expectedOut := if ok then bs.length else 0
  }

/-- H05 vectors (13): clean ASCII, HTAB, opaque bytes (`from_bytes` vs `from_str`), CR, LF, CRLF, NUL, DEL. -/
def vectorsH05 : List GoldenVector := [
  mkH05Vec "H05-01" false [],                                              -- ""
  mkH05Vec "H05-02" false [104, 101, 108, 108, 111],                       -- "hello"
  mkH05Vec "H05-03" false [111, 107, 9, 118, 49],                          -- "ok\tv1"
  mkH05Vec "H05-04" false [32, 126],                                       -- " ~"
  mkH05Vec "H05-05" true  [104, 105, 128, 255],                            -- opaque bytes valid in from_bytes
  mkH05Vec "H05-06" false [104, 105, 128, 255],                            -- opaque bytes rejected in from_str
  mkH05Vec "H05-07" false [111, 107, 13, 10, 88, 58, 32, 49],              -- "ok\r\nX: 1" (CVE-2017-18587!)
  mkH05Vec "H05-08" true  [111, 107, 13, 10, 88, 58, 32, 49],              -- CRLF rejected in from_bytes
  mkH05Vec "H05-09" true  [111, 107, 10, 83],                              -- LF rejected
  mkH05Vec "H05-10" true  [111, 107, 13, 83],                              -- CR rejected
  mkH05Vec "H05-11" true  [111, 107, 0],                                   -- NUL rejected
  mkH05Vec "H05-12" true  [111, 107, 127],                                 -- DEL rejected
  mkH05Vec "H05-13" true  [7, 65]                                          -- BEL CTL rejected
]

/-- Helper constructing an H06 `MaybeUninit<HeaderIndices>` bounds vector from `h1HeaderIndicesInitGate`. -/
def mkH06Vec (id : String) (hdrCount maxHdrCap nameLen : Nat) : GoldenVector :=
  let bufLen := nameLen + hdrCount * 16 + 64
  let ok := h1HeaderIndicesInitGate hdrCount maxHdrCap 18 nameLen bufLen
  {
    id := id, caseId := "H06", kind := "h06_hdr_bounds",
    a := hdrCount, b := maxHdrCap, c := nameLen, d := bufLen,
    flag := ok, bytes := [], expectedOk := ok,
    expectedOut := if ok then 200 else 431
  }

/-- H06 vectors (13): header counts vs `max_headers` cap and name lengths around `65535`/`65536`. -/
def vectorsH06 : List GoldenVector := [
  mkH06Vec "H06-01" 1 8 4,
  mkH06Vec "H06-02" 2 8 16,
  mkH06Vec "H06-03" 4 8 64,
  mkH06Vec "H06-04" 8 8 12,
  mkH06Vec "H06-05" 9 8 12,
  mkH06Vec "H06-06" 16 10 8,
  mkH06Vec "H06-07" 1 10 1024,
  mkH06Vec "H06-08" 1 10 4096,
  mkH06Vec "H06-09" 1 10 32768,
  mkH06Vec "H06-10" 1 10 65535,
  mkH06Vec "H06-11" 1 10 65536,
  mkH06Vec "H06-12" 1 10 65537,
  mkH06Vec "H06-13" 1 10 70000
]

/-- Helper constructing an H07 empty-DATA flood vector with encoded HTTP/2 9-byte DATA header. -/
def mkH07Vec (id : String) (numEmpty : Nat) (sendNonEmptyBetween : Bool) : GoldenVector :=
  let ok := h2EmptyDataBatchAccept numEmpty H2_MAX_RECV_EMPTY_DATA_FRAMES sendNonEmptyBetween
  let hdrBytes := encodeH2FrameHeader { payloadLen := 0, frameType := 0, flags := 0, streamId := 1 }
  {
    id := id, caseId := "H07", kind := "h07_h2_empty_data",
    a := numEmpty, b := H2_MAX_RECV_EMPTY_DATA_FRAMES, c := 1, d := 0,
    flag := sendNonEmptyBetween, bytes := hdrBytes, expectedOk := ok,
    expectedOut := if ok then 0 else 11
  }

/-- H07 vectors (13): 0..101 empty frames (accepted: 1 allowance + 100 charged), >= 102 rejected (`ENHANCE_YOUR_CALM = 11`). -/
def vectorsH07 : List GoldenVector := [
  mkH07Vec "H07-01" 0 false,
  mkH07Vec "H07-02" 1 false,
  mkH07Vec "H07-03" 2 false,
  mkH07Vec "H07-04" 10 false,
  mkH07Vec "H07-05" 50 false,
  mkH07Vec "H07-06" 99 false,
  mkH07Vec "H07-07" 100 false,
  mkH07Vec "H07-08" 101 false,
  mkH07Vec "H07-09" 102 false,
  mkH07Vec "H07-10" 105 false,
  mkH07Vec "H07-11" 120 false,
  mkH07Vec "H07-12" 150 false,
  mkH07Vec "H07-13" 20 true
]

/-- Helper constructing an H08 `CONTINUATION` flood vector with encoded 9-byte CONTINUATION header. -/
def mkH08Vec (id : String) (numNonFinal headerMax frameMax : Nat) : GoldenVector :=
  let maxC := calcMaxContinuationFrames headerMax frameMax
  let ok := h2ContinuationBatchAccept numNonFinal headerMax frameMax
  let hdrBytes := encodeH2FrameHeader { payloadLen := 0, frameType := 9, flags := 0, streamId := 1 }
  {
    id := id, caseId := "H08", kind := "h08_h2_continuation",
    a := numNonFinal, b := headerMax, c := frameMax, d := maxC,
    flag := ok, bytes := hdrBytes, expectedOk := ok,
    expectedOut := maxC
  }

/-- H08 vectors (13): varying `headerMax`, `frameMax`, and `numNonFinal` around `calcMaxContinuationFrames`. -/
def vectorsH08 : List GoldenVector := [
  mkH08Vec "H08-01" 0 16384 16384,
  mkH08Vec "H08-02" 1 16384 16384,
  mkH08Vec "H08-03" 3 16384 16384,
  mkH08Vec "H08-04" 5 16384 16384,
  mkH08Vec "H08-05" 6 16384 16384,
  mkH08Vec "H08-06" 10 16384 16384,
  mkH08Vec "H08-07" 5 65536 16384,
  mkH08Vec "H08-08" 6 65536 16384,
  mkH08Vec "H08-09" 9 131072 16384,
  mkH08Vec "H08-10" 10 131072 16384,
  mkH08Vec "H08-11" 11 131072 16384,
  mkH08Vec "H08-12" 5 32768 32768,
  mkH08Vec "H08-13" 6 32768 32768
]

/-- Helper constructing an H09 local error-reset budget vector from `h2LocalErrorResetGate`. -/
def mkH09Vec (id : String) (numInvalidStreams maxLocalResets : Nat) : GoldenVector :=
  let ok := match numInvalidStreams with
    | 0 => true
    | k + 1 => h2LocalErrorResetGate k maxLocalResets
  let hdrBytes := encodeH2FrameHeader { payloadLen := 4, frameType := 3, flags := 0, streamId := 1 }
  {
    id := id, caseId := "H09", kind := "h09_h2_local_reset",
    a := numInvalidStreams, b := maxLocalResets, c := 0, d := 0,
    flag := ok, bytes := hdrBytes, expectedOk := ok,
    expectedOut := if ok then 0 else 11
  }

/-- H09 vectors (13): `numInvalidStreams` vs `max_local_error_reset_streams` exact boundaries. -/
def vectorsH09 : List GoldenVector := [
  mkH09Vec "H09-01" 0 4,
  mkH09Vec "H09-02" 1 4,
  mkH09Vec "H09-03" 2 4,
  mkH09Vec "H09-04" 4 4,
  mkH09Vec "H09-05" 5 4,
  mkH09Vec "H09-06" 7 4,
  mkH09Vec "H09-07" 1 1,
  mkH09Vec "H09-08" 2 1,
  mkH09Vec "H09-09" 1 0,
  mkH09Vec "H09-10" 3 3,
  mkH09Vec "H09-11" 4 3,
  mkH09Vec "H09-12" 6 6,
  mkH09Vec "H09-13" 7 6
]

/-- Helper constructing an H10 remote pending-accept reset vector from `h2RemotePendingResetGate`. -/
def mkH10Vec (id : String) (numRapidResets maxPendingResets : Nat) : GoldenVector :=
  let ok := match numRapidResets with
    | 0 => true
    | k + 1 => h2RemotePendingResetGate true k maxPendingResets
  let hdrBytes := encodeH2FrameHeader { payloadLen := 4, frameType := 3, flags := 0, streamId := 3 }
  {
    id := id, caseId := "H10", kind := "h10_h2_remote_reset",
    a := numRapidResets, b := maxPendingResets, c := 0, d := 0,
    flag := ok, bytes := hdrBytes, expectedOk := ok,
    expectedOut := if ok then 0 else 11
  }

/-- H10 vectors (13): pending-accept `RST_STREAM` flood counts vs `max_pending_accept_reset_streams`. -/
def vectorsH10 : List GoldenVector := [
  mkH10Vec "H10-01" 0 4,
  mkH10Vec "H10-02" 1 4,
  mkH10Vec "H10-03" 3 4,
  mkH10Vec "H10-04" 4 4,
  mkH10Vec "H10-05" 5 4,
  mkH10Vec "H10-06" 8 4,
  mkH10Vec "H10-07" 1 1,
  mkH10Vec "H10-08" 2 1,
  mkH10Vec "H10-09" 2 2,
  mkH10Vec "H10-10" 3 2,
  mkH10Vec "H10-11" 5 5,
  mkH10Vec "H10-12" 6 5,
  mkH10Vec "H10-13" 1 0
]

/-- Helper constructing an H11 `HeaderMap::try_reserve` capacity vector from `headerMapTryReserve`. -/
def mkH11Vec (id : String) (curLen additional : Nat) (useUsizeMax : Bool) : GoldenVector :=
  let addArg := if useUsizeMax then U64_MAX else additional
  match headerMapTryReserve curLen addArg U64_MAX with
  | some rawCap =>
    {
      id := id, caseId := "H11", kind := "h11_headermap_reserve",
      a := curLen, b := additional, c := rawCap, d := usableCapacity rawCap,
      flag := useUsizeMax, bytes := [], expectedOk := true,
      expectedOut := usableCapacity rawCap
    }
  | none =>
    {
      id := id, caseId := "H11", kind := "h11_headermap_reserve",
      a := curLen, b := additional, c := 0, d := 0,
      flag := useUsizeMax, bytes := [], expectedOk := false,
      expectedOut := 0
    }

/-- H11 vectors (13): `0`, small, power-of-2 boundaries, exact `24576` max usable, `24577` first reject, `usize::MAX`. -/
def vectorsH11 : List GoldenVector := [
  mkH11Vec "H11-01" 0 0 false,
  mkH11Vec "H11-02" 0 1 false,
  mkH11Vec "H11-03" 0 6 false,
  mkH11Vec "H11-04" 0 10 false,
  mkH11Vec "H11-05" 2 100 false,
  mkH11Vec "H11-06" 0 1000 false,
  mkH11Vec "H11-07" 0 16384 false,
  mkH11Vec "H11-08" 0 24575 false,
  mkH11Vec "H11-09" 0 24576 false,
  mkH11Vec "H11-10" 0 24577 false,
  mkH11Vec "H11-11" 1 24576 false,
  mkH11Vec "H11-12" 0 32768 false,
  mkH11Vec "H11-13" 1 0 true
]

/-- Helper constructing an H12 `HeaderMap::drain` linear-ownership vector. -/
def mkH12Vec (id : String) (initialLen consumedCount : Nat) (forgetDrain : Bool) : GoldenVector :=
  let drops := cleanDrainTotalDrops initialLen consumedCount forgetDrain
  let ok := headerMapDrainLinearGate 0 consumedCount 0
  {
    id := id, caseId := "H12", kind := "h12_headermap_drain",
    a := initialLen, b := consumedCount, c := drops, d := 0,
    flag := forgetDrain, bytes := [], expectedOk := ok,
    expectedOut := drops
  }

/-- H12 vectors (13): full drain, partial drain + drop, partial drain + `mem::forget` (0 double-drops). -/
def vectorsH12 : List GoldenVector := [
  mkH12Vec "H12-01" 0 0 false,
  mkH12Vec "H12-02" 1 1 false,
  mkH12Vec "H12-03" 3 3 false,
  mkH12Vec "H12-04" 5 5 false,
  mkH12Vec "H12-05" 3 0 false,
  mkH12Vec "H12-06" 3 1 false,
  mkH12Vec "H12-07" 5 2 false,
  mkH12Vec "H12-08" 1 0 true,
  mkH12Vec "H12-09" 1 1 true,
  mkH12Vec "H12-10" 2 1 true,
  mkH12Vec "H12-11" 3 1 true,
  mkH12Vec "H12-12" 4 2 true,
  mkH12Vec "H12-13" 6 3 true
]

/-- Complete 156-vector canonical parity suite (`13 × 12 = 156 >= 144`). -/
def allGoldenVectors : List GoldenVector :=
  vectorsH01 ++ vectorsH02 ++ vectorsH03 ++ vectorsH04 ++
  vectorsH05 ++ vectorsH06 ++ vectorsH07 ++ vectorsH08 ++
  vectorsH09 ++ vectorsH10 ++ vectorsH11 ++ vectorsH12

/-- JSON serialization of one `GoldenVector` via `ConstellationCore.WireJson`. -/
def vectorToJson (v : GoldenVector) : String :=
  jObj [
    jField "id" (jStr v.id),
    jField "case_id" (jStr v.caseId),
    jField "kind" (jStr v.kind),
    jField "a" (jNat v.a),
    jField "b" (jNat v.b),
    jField "c" (jNat v.c),
    jField "d" (jNat v.d),
    jField "flag" (jBool v.flag),
    jField "bytes" (jNatList v.bytes),
    jField "expected_ok" (jBool v.expectedOk),
    jField "expected_out" (jNat v.expectedOut)
  ]

/-- Deterministic JSON document for `artifacts/golden_vectors.json` (single trailing LF). -/
def goldenVectorsJson : String :=
  let vecJson := jArr (allGoldenVectors.map vectorToJson)
  jObj [
    jField "schema_version" (jStr "hyper-golden-vectors-v1"),
    jField "project" (jStr "HyperCodeCert"),
    jField "total_vectors" (jNat allGoldenVectors.length),
    jField "vectors" vecJson
  ] ++ "\n"

/-- Per-advisory length sanity lemmas (`rfl`, 0 axioms, fast kernel reduction). -/
theorem vectorsH01_len : vectorsH01.length = 13 := rfl
theorem vectorsH02_len : vectorsH02.length = 13 := rfl
theorem vectorsH03_len : vectorsH03.length = 13 := rfl
theorem vectorsH04_len : vectorsH04.length = 13 := rfl
theorem vectorsH05_len : vectorsH05.length = 13 := rfl
theorem vectorsH06_len : vectorsH06.length = 13 := rfl
theorem vectorsH07_len : vectorsH07.length = 13 := rfl
theorem vectorsH08_len : vectorsH08.length = 13 := rfl
theorem vectorsH09_len : vectorsH09.length = 13 := rfl
theorem vectorsH10_len : vectorsH10.length = 13 := rfl
theorem vectorsH11_len : vectorsH11.length = 13 := rfl
theorem vectorsH12_len : vectorsH12.length = 13 := rfl

theorem allGoldenVectors_length : allGoldenVectors.length = 156 := by
  unfold allGoldenVectors
  simp only [List.length_append,
    vectorsH01_len, vectorsH02_len, vectorsH03_len, vectorsH04_len,
    vectorsH05_len, vectorsH06_len, vectorsH07_len, vectorsH08_len,
    vectorsH09_len, vectorsH10_len, vectorsH11_len, vectorsH12_len]

end HyperCodeCert.Spec.VectorSchema
