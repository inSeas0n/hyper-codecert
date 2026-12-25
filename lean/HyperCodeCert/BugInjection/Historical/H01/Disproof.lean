/-
  HyperCodeCert.BugInjection.Historical.H01.Disproof — Reverted H01 Violates Tier-1 Spec (CVE-2020-35863)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H01.Witness

namespace HyperCodeCert.BugInjection.Historical.H01

open ConstellationCore.Protocol
open HyperCodeCert.Spec
open HyperCodeCert.Spec.SlotAH1FramingSmuggling

theorem buggy_not_safe : ¬ H1ServerDualFramingSafe buggyH1ServerDualFraming := by
  intro hSafe
  have hDual := (hSafe true true).1 rfl rfl
  rw [buggy_dual_exposes_cl_and_keepalive] at hDual
  exact Bool.noConfusion (congrArg Prod.fst hDual)

theorem buggy_get_not_safe : ¬ H1ClientGetUnknownBodySafe buggyH1ClientEmitChunked := by
  intro hSafe
  have hGet := (hSafe true false false).1 rfl rfl rfl
  rw [buggy_get_emits_chunked_body] at hGet
  exact Bool.noConfusion hGet

theorem buggy_transsys_not_safe :
    ¬ (∀ s, Reachable h1ConnRevertedSys s → h1ConnSafeInv s) := by
  intro hAll
  rcases buggy_reverted_reaches_desync with ⟨s, hReach, hBad⟩
  exact hBad (hAll s hReach)

end HyperCodeCert.BugInjection.Historical.H01
