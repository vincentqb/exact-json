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

def readValue (sp : Spelling) (maxDepth : Nat) : IO (Except String Value) := do
  let stdin ← IO.getStdin
  let reader := Value.reader sp maxDepth
  let mut state : Except ReadError Reader := .ok reader.start
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    match state with
    | .ok r => state := reader.fold r chunk
    | .error _ => break
  return (state.bind reader.finish).mapError ReadError.text

def readLinesStream (sp : Spelling) (maxDepth : Nat) (emit : Value → IO Unit) : IO (Except String Nat) := do
  let stdin ← IO.getStdin
  let reader := (Value.reader sp maxDepth).lines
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
    let v ← (Value.read .canonical maxDepth b).mapError ReadError.text
    if toValue a == v then pure 1 else throw s!"not the text of a value of this type: it would be written {encode a}"
  else do
    let as ← (decodeLines (α := α) maxDepth b).mapError (LinesError.text DecodeError.text)
    if (encodeLines as).toUTF8 == b then pure as.size
    else
      let vs ← (Value.readLines .canonical maxDepth b).mapError (LinesError.text ReadError.text)
      match ((as.zip vs).toList.zipIdx.find? fun ((a, v), _) => !(toValue a == v)) with
      | some ((a, _), i) => throw s!"line {i + 1}: not the text of a value of this type: it would be written {encode a}"
      | none => throw "the decoded lines are written differently"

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
  | "Example.Event" => some (checkAs Example.Event)
  | "Example.Call" => some (checkAs Example.Call)
  | "Example.Ref" => some (checkAs Example.Ref)
  | "Example.Outcome" => some (checkAs Example.Outcome)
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
      if lines then (·.map fun _ => ()) <$> readLinesStream .any maxDepth fun v => IO.print (Value.renderLines #[v])
      else do
        match ← readValue .any maxDepth with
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
      if value then finish ((← readValue .canonical maxDepth).map fun _ => 1)
      else finish (← readLinesStream .canonical maxDepth fun _ => pure ())
    | ["--as", type] =>
      match typedCheck type with
      | some check => finish (check value maxDepth (← readBytes))
      | none => do IO.eprint usage; return 2
    | _ => do IO.eprint usage; return 2
  | _ =>
    IO.eprint usage
    return 2

end
