/-
  HyperCodeCert.BugInjection.Historical.H03.Witness — CVE-2021-32714 / GHSA-5h46-h7hh-c6x9
  Reverts checked_mul/checked_add in hyper/src/proto/h1/decode.rs to wrapping mod 2^64 arithmetic.
-/
import HyperCodeCert.Spec.SecuritySpec

namespace HyperCodeCert.BugInjection.Historical.H03

open HyperCodeCert.Spec

def POW64_MOD : Nat := 18446744073709551616

/-- Reverted H03 step: wraps `acc * 16 + digit` modulo `2^64` instead of returning `none` on overflow. -/
def buggyChunkHexStep (acc digit : Nat) : Option Nat :=
  if Nat.blt digit 16 then
    some ((acc * 16 + digit) % POW64_MOD)
  else
    none

/-- Exact Z3 witness: `acc = 0x1000000000000000`, `digit = 0` -> exact `2^64`, wraps to `0`. -/
def witnessAcc : Nat := 1152921504606846976

theorem buggy_wraps_to_zero :
    buggyChunkHexStep witnessAcc 0 = some 0 := rfl

theorem witness_overflows_u64 : U64_MAX < witnessAcc * 16 + 0 := by decide

end HyperCodeCert.BugInjection.Historical.H03
