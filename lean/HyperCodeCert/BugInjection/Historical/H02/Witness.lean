/-
  HyperCodeCert.BugInjection.Historical.H02.Witness — CVE-2021-21299 / GHSA-6hfq-h8hq-87mf
  Reverts `else { is_te_chunked = false; }` in hyper/src/proto/h1/role.rs (sticky chunked flag across multi-TE).
-/
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.BugInjection.Historical.H02

open HyperCodeCert.Spec

/-- Reverted H02 fold: once any TE header is `chunked`, subsequent non-chunked TE headers fail to clear `isChunked`. -/
def buggyH1TeFold : Bool → Bool → List Bool → Bool × Bool
  | isTe, isChunked, [] => (isTe, isChunked)
  | _, isChunked, b :: rest => buggyH1TeFold true (isChunked || b) rest

def buggyH1MultiTeChunkedGate (tes : List Bool) : Bool :=
  let st := buggyH1TeFold false false tes
  (!st.1) || st.2

/-- Concrete smuggling witness: `Transfer-Encoding: chunked` followed by `Transfer-Encoding: identity`. -/
def witnessMultiTe : List Bool := [true, false]

theorem buggy_accepts_nonfinal_chunked :
    buggyH1MultiTeChunkedGate witnessMultiTe = true := rfl

theorem witness_not_ends_chunked : ¬ teEndsWithChunked witnessMultiTe := by
  intro h
  exact Bool.noConfusion h

end HyperCodeCert.BugInjection.Historical.H02
