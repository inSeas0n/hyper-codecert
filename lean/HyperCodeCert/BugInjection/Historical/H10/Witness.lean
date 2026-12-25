/-
  HyperCodeCert.BugInjection.Historical.H10.Witness — CVE-2023-26964 / GHSA-f8vr-r385-rh5r
  Reverts `can_inc_num_remote_reset_streams` pending-accept cap in h2/src/proto/streams/recv.rs.
-/
import Vendor.ConstellationCoreSingle
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

namespace HyperCodeCert.BugInjection.Historical.H10

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotBH2FrameFloodReclaim

/-- Reverted H10 gate: permits unbounded remotely reset streams to accumulate in `pending_accept`. -/
def buggyH2RemotePendingResetGate (_isPending : Bool) (_curRemote _maxRemote : Nat) : Bool := true

def h2StreamReclaimRevertedSys (maxC maxP : Nat) : TransSys H2StreamReclaimState :=
  {
    init := fun s => s = h2StreamReclaimInit maxC maxP
    step := H2StreamReclaimStep buggyH2RemotePendingResetGate
  }

theorem buggy_allows_unbounded_pending_resets :
    buggyH2RemotePendingResetGate true 4 4 = true := rfl

theorem buggy_reverted_reaches_breach :
    ∃ s, Reachable (h2StreamReclaimRevertedSys 1 0) s ∧ ¬ h2StreamReclaimSafeInv s := by
  let s1 : H2StreamReclaimState := {
    activeStreams := 1, maxConcurrent := 1, pendingRemoteResets := 0, maxPendingResets := 0,
    goAwaySent := false, reclaimBreached := false
  }
  let s2 : H2StreamReclaimState := {
    activeStreams := 0, maxConcurrent := 1, pendingRemoteResets := 1, maxPendingResets := 0,
    goAwaySent := false, reclaimBreached := true
  }
  refine ⟨s2, ?_, ?_⟩
  · apply Reachable.step (s := s1)
    · apply Reachable.step (s := h2StreamReclaimInit 1 0)
      · exact Reachable.init rfl
      · exact H2StreamReclaimStep.openStream (h2StreamReclaimInit 1 0) rfl (Nat.succ_pos 0)
    · exact H2StreamReclaimStep.remoteResetPending s1 rfl (Nat.succ_pos 0)
  · intro hSafe
    exact Bool.noConfusion hSafe.2.2.2

end HyperCodeCert.BugInjection.Historical.H10
