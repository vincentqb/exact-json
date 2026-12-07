module

public import ExactJSON.Codec
public import ExactJSON.Framing
public import ExactJSON.DateTime
public import ExactJSON.ShapesDerived
import ExactJSON.Solution

open ExactJSON

def usage : String :=
  "usage: exactjson check [--depth N] [--value] [--as TYPE] < input.jsonl\n" ++
  "  exit 1 at the first line that is not canonical JSON Lines (of a value of TYPE)\n" ++
  "  with --value, unless the input is the canonical text of one value (of TYPE)\n" ++
  "       exactjson canon [--depth N] [--lines] < input.json\n" ++
  "  write the canonical text of the JSON text (or of each line)\n" ++
  "  values nested deeper than N (by default 1000) are rejected\n"

def readValue (maxDepth : Nat) : IO (Except String Value) := do
  let stdin ← IO.getStdin
  let reader := Value.reader maxDepth
  let mut state : Except ReadError Reader := .ok reader.start
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    match state with
    | .ok r => state := reader.fold r chunk
    | .error _ => break
  return (state.bind reader.finish).mapError ReadError.text

def readLinesStream (maxDepth : Nat) (emit : Value → IO Unit) : IO (Except String Nat) := do
  let stdin ← IO.getStdin
  let reader := (Value.reader maxDepth).lines
  let mut lines : Lines Reader := reader.start
  let mut count := 0
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let (next, results) := reader.feed lines chunk
    lines := next
    for result in results do
      match result with
      | .ok v =>
        emit v
        count := count + 1
      | .error e => return .error ((LinesError.line count e).text ReadError.text)
  match reader.finish lines with
  | none => return .ok count
  | some _ => return .error ((LinesError.unended (ε := ReadError)).text ReadError.text)

/-- Checks that standard input is canonical JSON Lines, a line at a time. -/
def checkLinesStream (maxDepth : Nat) : IO (Except String Nat) := do
  let stdin ← IO.getStdin
  let mut line := ByteArray.empty
  let mut count := 0
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let mut start := 0
    for h : i in [0:chunk.size] do
      if chunk[i]'h.2.1 = 10 then
        line := line ++ chunk.extract start i
        match Value.readCanonical maxDepth line with
        | .ok _ => count := count + 1
        | .error e => return .error ((LinesError.line count e).text ReadError.text)
        line := .empty
        start := i + 1
    line := line ++ chunk.extract start chunk.size
  if line.isEmpty then return .ok count
  else return .error ((LinesError.unended (ε := ReadError)).text ReadError.text)

/-- The lines of `b`, each without its line feed. -/
def lineSlices (b : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i]'h.2.1 = 10 then
      out := out.push (b.extract start i)
      start := i + 1
  return out

def readBytes : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

public section

def checkAs (α : Type) [ToValue α] [FromValue α] (value : Bool) (maxDepth : Nat) (b : ByteArray) :
    Except String Nat :=
  if value then do
    let a ← (decode (α := α) maxDepth b).mapError DecodeError.text
    if (encode a).toUTF8 = b then return 1
    let v ← (Value.readCanonical maxDepth b).mapError ReadError.text
    if toValue a == v then throw "the decoded value is written differently"
    throw s!"not the text of a value of this type: it would be written {encode a}"
  else do
    let as ← (decodeLines (α := α) maxDepth b).mapError (LinesError.text DecodeError.text)
    if (encodeLines as).toUTF8 = b then return as.size
    let vs ← (Value.readLines maxDepth b).mapError (LinesError.text ReadError.text)
    for ((a, v), l, i) in (as.zip vs).zip ((lineSlices b).zipIdx) do
      let c := v.render.toUTF8
      if c ≠ l then throw ((LinesError.line i (notCanonical c l)).text ReadError.text)
      if !(toValue a == v) then
        throw s!"line {i + 1}: not the text of a value of this type: it would be written {encode a}"
    throw "the decoded lines are written differently"

def typedCheck : String → Option (Bool → Nat → ByteArray → Except String Nat)
  | "String" => some (checkAs String)
  | "Bool" => some (checkAs Bool)
  | "Int" => some (checkAs Int)
  | "Nat" => some (checkAs Nat)
  | "UInt8" => some (checkAs (UInt8))
  | "UInt16" => some (checkAs (UInt16))
  | "UInt32" => some (checkAs (UInt32))
  | "UInt64" => some (checkAs (UInt64))
  | "Int8" => some (checkAs (Int8))
  | "Int16" => some (checkAs (Int16))
  | "Int32" => some (checkAs (Int32))
  | "Int64" => some (checkAs (Int64))
  | "FiniteFloat" => some (checkAs FiniteFloat)
  | "Decimal" => some (checkAs Decimal)
  | "Char" => some (checkAs Char)
  | "Array Nat" => some (checkAs (Array Nat))
  | "List Nat" => some (checkAs (List Nat))
  | "Nat × String" => some (checkAs (Nat × String))
  | "Option Nat" => some (checkAs (Option Nat))
  | "ExtTreeMap String Nat" => some (checkAs (Std.ExtTreeMap String Nat))
  | "LocalDate" => some (checkAs LocalDate)
  | "LocalTime" => some (checkAs LocalTime)
  | "LocalDateTime" => some (checkAs LocalDateTime)
  | "OffsetDateTime" => some (checkAs OffsetDateTime)
  | "DateTime" => some (checkAs DateTime)
  | "Example.Point" => some (checkAs Example.Point)
  | "Example.Shape" => some (checkAs Example.Shape)
  | "Example.Envelope" => some (checkAs Example.Envelope)
  | "Example.Outline" => some (checkAs Example.Outline)
  | "Example.Thread" => some (checkAs Example.Thread)
  | _ => none

def depthFlag : List String → Option (Nat × List String)
  | "--depth" :: n :: rest => n.toNat?.map fun d => (d, rest)
  | rest => some (1000, rest)

def finish (result : Except String Nat) : IO UInt32 := do
  match result with
  | .ok count =>
    IO.eprintln s!"exactjson: {count} canonical {if count == 1 then "text" else "texts"}"
    return 0
  | .error e =>
    IO.eprintln s!"exactjson: {e}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "canon" :: flags =>
    let some (maxDepth, flags) := depthFlag flags | do IO.eprint usage; return 2
    let some lines := (match flags with
      | [] => some false
      | ["--lines"] => some true
      | _ => none)
      | do IO.eprint usage; return 2
    let result : Except String Unit ←
      if lines then (·.map fun _ => ()) <$> readLinesStream maxDepth fun v => IO.print (Value.renderLines #[v])
      else do
        match ← readValue maxDepth with
        | .ok v =>
          IO.print (Value.renderLines #[v])
          pure (.ok ())
        | .error e => pure (.error e)
    match result with
    | .ok () => return 0
    | .error e =>
      IO.eprintln s!"exactjson: {e}"
      return 1
  | "check" :: flags =>
    let some (maxDepth, flags) := depthFlag flags | do IO.eprint usage; return 2
    let (value, flags) := match flags with
      | "--value" :: rest => (true, rest)
      | rest => (false, rest)
    match flags with
    | [] =>
      if value then finish (((Value.readCanonical maxDepth (← readBytes)).map fun _ => 1).mapError ReadError.text)
      else finish (← checkLinesStream maxDepth)
    | ["--as", type] =>
      match typedCheck type with
      | some check => finish (check value maxDepth (← readBytes))
      | none => do IO.eprint usage; return 2
    | _ => do IO.eprint usage; return 2
  | _ =>
    IO.eprint usage
    return 2

end
