/-
  HyperCodeCert.BugInjection.Historical.H12.Disproof — Reverted H12 Violates Tier-1 Spec (CVE-2019-25009)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H12.Witness

namespace HyperCodeCert.BugInjection.Historical.H12

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotCHttpHeaderMapSafety

theorem buggy_not_safe : ¬ HeaderMapDrainLinearSafe buggyHeaderMapDrainLinearGate := by
  intro hSafe
  have hRej := (hSafe 2 1 2).1 (Or.inl (fun h => Nat.noConfusion h))
  rw [buggy_accepts_double_drop_state] at hRej
  exact Bool.noConfusion hRej

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable (headerMapDrainRevertedSys 2) s → HeaderMapDrainInvariant s.doubleDropped) := by
  intro hAll
  rcases buggy_reverted_reaches_double_drop with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H12
