/-
  EmitGoldenVectors — Executable Pure-Init Lean 4.37.0 Golden Vector Emitter
  Writes 156 canonical parity vectors (`>= 144`) via `ConstellationCore.WireJson` with single LF.
-/
import HyperCodeCert.Spec.VectorSchema

open HyperCodeCert.Spec.VectorSchema

def main (args : List String) : IO Unit := do
  let out := goldenVectorsJson
  match args with
  | ["--stdout"] =>
    IO.print out
  | ["--write", path] =>
    IO.FS.writeFile path out
  | [] =>
    IO.print out
  | _ =>
    IO.eprintln "Usage: emit_golden_vectors [--stdout | --write <path>]"
    IO.Process.exit 2
