module

public import ExactJSON.Codec
public import ExactJSON.Framing
public import ExactJSON.DateTime
public import ExactJSON.ShapesDerived
public import ExactJSON.Cli
import ExactJSON.Solution

open ExactJSON

def usage : String :=
  "usage: exactjson check [--depth N] [--value | --seq] [--as TYPE] < input.jsonl\n" ++
  "  report each line that is not canonical JSON Lines (of a value of TYPE), and exit 1 if there is one\n" ++
  "  with --value, exit 1 unless the input is the canonical text of one value (of TYPE)\n" ++
  "  with --seq, report each element of a JSON text sequence that is not canonical (of a value of TYPE)\n" ++
  "       exactjson canon [--depth N] [--lines | --seq] < input.json\n" ++
  "  write the canonical text of the JSON text, or of each line, or of each element of a JSON text\n" ++
  "  sequence as one; report each line or element that has none, and exit 1 if there is one\n" ++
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

/-- A framing error, with its inner error as text. -/
def shownFrame {ε : Type} (text : ε → String) : FrameError ε → FrameError String
  | .refused e => .refused (text e)
  | .unended => .unended
  | .unstarted => .unstarted

/-- Takes the results of parts in turn: writes each value by `emit`, or reports why a part has none. The parts are
numbered on from `count`, as the `noun` names them, except bytes before the first record separator of a JSON text
sequence. The new count, and whether every part so far has a value. -/
def takeParts {β : Type} (noun : String) (emit : β → IO Unit) (results : Array (Except (FrameError String) β)) :
    Nat × Bool → IO (Nat × Bool)
  | (count, ok) => do
    let mut count := count
    let mut ok := ok
    for result in results do
      match result with
      | .ok b =>
        count := count + 1
        emit b
      | .error .unstarted =>
        IO.eprintln s!"exactjson: {FrameError.text id .unstarted}"
        ok := false
      | .error e =>
        count := count + 1
        IO.eprintln s!"exactjson: {noun} {count}: {e.text id}"
        ok := false
    return (count, ok)

/-- Reads standard input by `reader` as its bytes arrive, and takes the result of each part in turn. The number of
parts, and whether each has a value. -/
def readFramed (reader : FramedReader.{0} (FrameError ReadError) Value) (noun : String) (emit : Value → IO Unit) :
    IO (Nat × Bool) := do
  let stdin ← IO.getStdin
  let shown := Array.map (Except.mapError (shownFrame ReadError.text))
  let mut state := reader.start
  let mut tally := (0, true)
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let (next, results) := reader.feed state chunk
    state := next
    tally ← takeParts noun emit (shown results) tally
  takeParts noun emit (shown (reader.finish state).toArray) tally

/-- Folds `take` over standard input as its bytes arrive, cut at the last place in each read where a part ends:
after a line feed, or with `seq` before a record separator. So each cut holds whole parts, but for the last, which
holds the bytes left at the end. -/
def foldBlocks {σ : Type} (seq : Bool) (init : σ) (take : σ → ByteArray → IO σ) : IO σ := do
  let stdin ← IO.getStdin
  let sep : UInt8 := if seq then 30 else 10
  let mut acc := init
  let mut rest := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let mut last := none
    for h : i in [0:chunk.size] do
      if chunk[i]'h.2.1 = sep then last := some (if seq then i else i + 1)
    match last with
    | some cut =>
      acc ← take acc (rest ++ chunk.extract 0 cut)
      rest := chunk.extract cut chunk.size
    | none => rest := rest ++ chunk
  take acc rest

public section

/-- A part's text without the bytes that frame it: a line's line feed, or an element's record separator and line
feed. -/
def unframed (seq : Bool) (b : ByteArray) : ByteArray := b.extract (if seq then 1 else 0) (b.size - 1)

/-- The parts of `b`, one for each result that `readEachLine` gives on it, or with `seq` `readEachElement`: each line
with its line feed, and the bytes after the last one, if any; or the bytes before the first record separator, if
any, and each element from its record separator on. -/
def parts (seq : Bool) (b : ByteArray) : Array ByteArray := Id.run do
  let sep : UInt8 := if seq then 30 else 10
  let mut out := #[]
  let mut start := 0
  for h : i in [0:b.size] do
    if b[i]'h.2.1 = sep then
      let cut := if seq then i else i + 1
      if start < cut then out := out.push (b.extract start cut)
      start := cut
  if start < b.size then out := out.push (b.extract start b.size)
  return out

/-- Whether `b` is canonical, and if not, why: as one text (`frame = none`), or part by part as JSON Lines
(`some false`) or a JSON text sequence (`some true`). A part is canonical when it is what `Value.renderLines` or
`Value.renderSeq` writes for the value that `Value.readLines` or `Value.readSeq` reads from it (`read_canonical`). -/
def canonical (frame : Option Bool) (maxDepth : Nat) (b : ByteArray) : Array (Except (FrameError String) Unit) :=
  match frame with
  | none => #[((Value.readCanonical maxDepth b).map fun _ => ()).mapError fun e => .refused e.text]
  | some seq => ((if seq then Value.readSeq maxDepth b else Value.readLines maxDepth b).zip (parts seq b)).map fun
    | (.ok v, p) =>
      if (if seq then Value.renderSeq #[v] else Value.renderLines #[v]).toUTF8 = p then .ok () else
        .error (.refused (notCanonical v.render.toUTF8 (unframed seq p)).text)
    | (.error e, _) => .error (shownFrame ReadError.text e)

/-- Whether `b` is the canonical text of a value of type `α`, and if not, why. -/
def checkText (α : Type) [ToValue α] [FromValue α] (maxDepth : Nat) (b : ByteArray) : Except String Unit := do
  let a ← (decode (α := α) maxDepth b).mapError DecodeError.text
  if (encode a).toUTF8 = b then return
  let v ← (Value.readCanonical maxDepth b).mapError ReadError.text
  if toValue a == v then throw "the decoded value is written differently"
  throw s!"not the text of a value of this type: it would be written {encode a}"

/-- `canonical` for the canonical text of a value of type `α`: a part is canonical when it is what `encodeLines` or
`encodeSeq` writes for the value that `decodeLines` or `decodeSeq` reads from it. -/
def checkAs (α : Type) [ToValue α] [FromValue α] (frame : Option Bool) (maxDepth : Nat) (b : ByteArray) :
    Array (Except (FrameError String) Unit) :=
  match frame with
  | none => #[(checkText α maxDepth b).mapError .refused]
  | some seq => ((if seq then decodeSeq (α := α) maxDepth b else decodeLines maxDepth b).zip (parts seq b)).map fun
    | (.ok a, p) =>
      if (if seq then encodeSeq #[a] else encodeLines #[a]).toUTF8 = p then .ok () else
        .error (.refused (match checkText α maxDepth (unframed seq p) with
          | .error why => why
          | .ok () => "the decoded value is written differently"))
    | (.error e, _) => .error (shownFrame DecodeError.text e)

def typedCheck : String → Option (Option Bool → Nat → ByteArray → Array (Except (FrameError String) Unit))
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
    match flags with
    | [] =>
      match ← readValue maxDepth with
      | .ok v =>
        IO.print (Value.renderLines #[v])
        return 0
      | .error e =>
        IO.eprintln s!"exactjson: {e}"
        return 1
    | ["--lines"] =>
      let (_, ok) ← readFramed (Value.reader maxDepth).lines "line" fun v => IO.print (Value.renderLines #[v])
      return if ok then 0 else 1
    | ["--seq"] =>
      let (_, ok) ← readFramed (Value.reader maxDepth).seq "element" fun v => IO.print (Value.renderSeq #[v])
      return if ok then 0 else 1
    | _ => do IO.eprint usage; return 2
  | "check" :: flags =>
    let some (maxDepth, flags) := depthFlag flags | do IO.eprint usage; return 2
    let (frame, flags) : Option Bool × List String := match flags with
      | "--value" :: rest => (none, rest)
      | "--seq" :: rest => (some true, rest)
      | rest => (some false, rest)
    let check? := match flags with
      | [] => some canonical
      | ["--as", type] => typedCheck type
      | _ => none
    let some check := check? | do IO.eprint usage; return 2
    match frame with
    | none =>
      let results := check none maxDepth (← readStdin)
      finish (match results with
        | #[.error e] => .error (e.text id)
        | _ => .ok 1)
    | some seq =>
      let (count, ok) ← foldBlocks seq (0, true) fun tally b =>
        takeParts (if seq then "element" else "line") (fun _ => pure ()) (check frame maxDepth b) tally
      if ok then finish (.ok count) else return 1
  | _ =>
    IO.eprint usage
    return 2

end
