module

public import ExactYAML
import ExactYAML.Solution

open ExactJSON ExactJSON.YAML

def usage : String :=
  "usage: exactyaml [--depth N] < input.yaml\n" ++
  "  write the JSON text of the value that the YAML text holds, as ExactJSON renders it, and a line feed\n" ++
  "  values nested deeper than N (by default 1000) are refused\n"

/-- The bytes of standard input. -/
def readStdin : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

public def main (args : List String) : IO UInt32 := do
  let maxDepth ← match args with
    | [] => pure 1000
    | ["--depth", n] => match n.toNat? with
      | some d => pure d
      | none => do IO.eprint usage; return 2
    | _ => do IO.eprint usage; return 2
  match read maxDepth (← readStdin) with
  | .ok v =>
    IO.println v.render
    return 0
  | .error e =>
    IO.eprintln s!"exactyaml: {e.text}"
    return 1
