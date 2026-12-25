/-
  HyperCodeCert.BugInjection.Historical.H01.Witness — CVE-2020-35863 / GHSA-h3qr-rq2j-74w4
  Reverts dual TE+CL stripping/keep-alive closure AND bodyless-GET unknown-body framing in hyper/src/proto/h1/role.rs.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotAH1FramingSmuggling

namespace HyperCodeCert.BugInjection.Historical.H01

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling

/-- Reverted H01a: keeps `Content-Length` and leaves `keepAlive = true` even when both TE & CL arrive. -/
def buggyH1ServerDualFraming (_hasTe _hasCl : Bool) : Bool × Bool :=
  (false, true)

/-- Reverted H01b: emits chunked body even for `GET`/`HEAD`/`CONNECT` with unknown body length. -/
def buggyH1ClientEmitChunked (_isBodyless _hasTe hasCl : Bool) : Bool :=
  !hasCl

/-- Reverted operational `H1ConnSys` sharing the exact violation observers of `h1ConnCleanSys`. -/
def h1ConnRevertedSys : TransSys H1ConnState :=
  { init := fun s => s = h1ConnInit, step := H1ConnStep buggyH1ServerDualFraming }

theorem buggy_dual_exposes_cl_and_keepalive :
    buggyH1ServerDualFraming true true = (false, true) := rfl

theorem buggy_get_emits_chunked_body :
    buggyH1ClientEmitChunked true false false = true := rfl

theorem buggy_reverted_reaches_desync :
    ∃ s, Reachable h1ConnRevertedSys s ∧ ¬ h1ConnSafeInv s := by
  let s1 : H1ConnState := {
    keepAlive := true
    dualHeaderExposed := true
    reusedAfterDual := true
    requestsServed := 1
  }
  refine ⟨s1, ?_, ?_⟩
  · apply Reachable.step (s := h1ConnInit)
    · exact Reachable.init rfl
    · exact H1ConnStep.serveRequest h1ConnInit true true rfl
  · intro hSafe
    exact Bool.noConfusion hSafe.1

end HyperCodeCert.BugInjection.Historical.H01
