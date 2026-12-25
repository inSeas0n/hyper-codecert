/-
  HyperCodeCert.BugInjection.Historical.H08.Witness — GHSA-q6cp-qfwq-4gcv
  Reverts `cnt > decoder.max_continuation_frames` check in h2/src/codec/framed_read.rs.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H08

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

/-- Reverted H08 gate: accepts unbounded non-final `CONTINUATION` frames without GOAWAY. -/
def buggyH2ContinuationFloodGate (_isEndHeaders : Bool) (_curCount _maxCont : Nat) : Bool := true

def h2ContinuationRevertedSys (maxCont : Nat) : TransSys H2ContinuationState :=
  { init := fun s => s = h2ContinuationInit maxCont, step := H2ContinuationStep buggyH2ContinuationFloodGate }

theorem buggy_accepts_continuation_flood :
    buggyH2ContinuationFloodGate false 5 5 = true := rfl

theorem buggy_reverted_reaches_flood :
    ∃ s, Reachable (h2ContinuationRevertedSys 0) s ∧ ¬ h2ContinuationSafeInv s := by
  let s1 : H2ContinuationState := {
    contCount := 1, maxCont := 0, inPartialBlock := true,
    goAwaySent := false, floodBreached := true
  }
  refine ⟨s1, ?_, ?_⟩
  · apply Reachable.step (s := h2ContinuationInit 0)
    · exact Reachable.init rfl
    · exact H2ContinuationStep.recvContinuation (h2ContinuationInit 0) false rfl rfl
  · intro hSafe
    exact Bool.noConfusion hSafe.2

end HyperCodeCert.BugInjection.Historical.H08
