/-
  HyperCodeCert.BugInjection.Historical.H07.Witness — GHSA-q83h-524g-xf6h
  Reverts `num_recv_empty_data_frames > MAX_RECV_EMPTY_DATA_FRAMES` check in h2/src/proto/streams/counts.rs.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H07

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

/-- Reverted H07 gate: unconditionally accepts empty non-final DATA frames regardless of cap. -/
def buggyH2EmptyDataGate (_chargedCount _maxEmpty : Nat) : Bool := true

def h2EmptyDataRevertedSys (maxEmpty : Nat) : TransSys H2EmptyDataState :=
  { init := fun s => s = h2EmptyDataInit maxEmpty, step := H2EmptyDataStep buggyH2EmptyDataGate }

theorem buggy_accepts_over_cap :
    buggyH2EmptyDataGate 101 100 = true := rfl

theorem buggy_reverted_reaches_flood :
    ∃ s, Reachable (h2EmptyDataRevertedSys 0) s ∧ ¬ h2EmptyDataSafeInv s := by
  let s1 : H2EmptyDataState := {
    chargedEmpty := 0, maxEmpty := 0, streamAllowsOneEmpty := false,
    goAwaySent := false, floodBreached := false
  }
  let s2 : H2EmptyDataState := {
    chargedEmpty := 1, maxEmpty := 0, streamAllowsOneEmpty := false,
    goAwaySent := false, floodBreached := true
  }
  refine ⟨s2, ?_, ?_⟩
  · apply Reachable.step (s := s1)
    · apply Reachable.step (s := h2EmptyDataInit 0)
      · exact Reachable.init rfl
      · exact H2EmptyDataStep.recvEmptyUsingAllowance (h2EmptyDataInit 0) rfl rfl
    · exact H2EmptyDataStep.recvEmptyCharged s1 rfl rfl
  · intro hSafe
    exact Bool.noConfusion hSafe.2

end HyperCodeCert.BugInjection.Historical.H07
