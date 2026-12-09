module

public import ExactJSON.Read

public section

namespace ExactJSON

/-- The bytes of standard input. -/
def readStdin : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

/-- The `main` of `exact` followed by `format` in lower case (`exactyaml`, `exacttoml`), the program that reads by
`read` the `noun` that a `format` text holds. With no arguments, it writes the JSON text of what standard input
holds, read within depth 1000, as ExactJSON renders it, and a line feed, and returns 0; when `read` refuses the
input, it writes why and returns 1; with any argument, it writes the usage and returns 2. -/
def readerMain (format noun : String) (read : Nat → ByteArray → Except ReadError Value) (args : List String) :
    IO UInt32 := do
  let name := "exact" ++ format.toLower
  unless args.isEmpty do
    IO.eprint <| s!"usage: {name} < input.{format.toLower}\n" ++
      s!"  write the JSON text of the {noun} that the {format} text holds, as ExactJSON renders it, and a line feed\n" ++
      "  values nested deeper than 1000 are refused\n"
    return 2
  match read 1000 (← readStdin) with
  | .ok v =>
    IO.println v.render
    return 0
  | .error e =>
    IO.eprintln s!"{name}: {e.text}"
    return 1

end ExactJSON
