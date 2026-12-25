/-
  HyperCodeCert.BugInjection.Historical.H06.Disproof — Reverted H06 Violates Tier-1 Spec (GHSA-f67m-9j94-qv9j)
-/
import HyperCodeCert.Spec.SecuritySpec
import HyperCodeCert.BugInjection.Historical.H06.Witness

namespace HyperCodeCert.BugInjection.Historical.H06

open HyperCodeCert.Spec

theorem buggy_not_safe : ¬ H1HeaderIndicesInitSafe buggyH1HeaderIndicesInitGate := by
  intro hSafe
  have hRej := (hSafe 1 10 18 65536 70000).1 (Or.inr (Or.inl (Nat.le_refl 65536)))
  rw [buggy_accepts_oversized_header_name] at hRej
  exact Bool.noConfusion hRej

end HyperCodeCert.BugInjection.Historical.H06
