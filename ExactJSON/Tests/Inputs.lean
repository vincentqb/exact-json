module

public import ExactJSON.Read
public import ExactJSON.Framing
public import ExactJSON.Codec
public import ExactJSON.Write
public import SoftwareChallenge.Tests
import ExactJSON.Tests.Lines
meta import SoftwareChallenge

public section

open ExactJSON

def keyed (i : Nat) : String := "\"k" ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def canonText (t : String) : String :=
  match (Value.reader 100000000).run t.toUTF8 with
  | .ok v => v.render
  | .error _ => t

def prefixKey (pre : String) (i : Nat) : String :=
  "\"" ++ pre ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def adversarialAt (n : Nat) : List (String × Bool × Nat × String) :=
  let plen := n / 5000 + 1
  let pre := String.ofList (List.replicate plen 'p')
  let kcount := n / (plen + 12)
  let prefixSorted := "{" ++ ",".intercalate ((List.range kcount).map (prefixKey pre)) ++ "}"
  let prefixReversed := "{" ++ ",".intercalate ((List.range kcount).reverse.map (prefixKey pre)) ++ "}"
  let tiny := "[" ++ ",".intercalate (List.replicate (n / 8) "{\"a\":1}") ++ "]"
  let escapes := "\"" ++ String.join (List.replicate (n / 14) "\\n\\t\\u0001\\\"\\\\") ++ "\""
  let surrogates := "\"" ++ String.join (List.replicate (n / 12) "\\ud83d\\ude00") ++ "\""
  let raw4 := "\"" ++ String.join (List.replicate (n / 4) (String.singleton (Char.ofNat 0x1F600))) ++ "\""
  let limit := n / 5
  let atLimit := String.ofList (List.replicate limit '[') ++ "1" ++ String.ofList (List.replicate limit ']')
  let spaced := "[1" ++ String.join (List.replicate (n / 20) "                ,  1") ++ "]"
  let numbers := "[" ++ ",".intercalate (List.replicate (n / 18) "1,-2.5,3e7,0.001") ++ "]"
  [("shared prefix sorted any", false, 10, prefixSorted),
    ("shared prefix sorted canonical", true, 10, prefixSorted),
    ("shared prefix reversed any", false, 10, prefixReversed),
    ("shared prefix reversed canonical", true, 10, prefixReversed),
    ("tiny tables any", false, 10, tiny), ("tiny tables canonical", true, 10, tiny),
    ("escapes any", false, 10, escapes), ("escapes canonical", true, 10, escapes),
    ("surrogate escapes any", false, 10, surrogates),
    ("raw 4-byte any", false, 10, raw4), ("raw 4-byte canonical", true, 10, raw4),
    ("depth at limit any", false, limit, atLimit), ("depth at limit canonical", true, limit, atLimit),
    ("whitespace any", false, 10, spaced),
    ("short numbers any", false, 10, numbers), ("short numbers canonical", true, 10, canonText numbers)]

def refusedFamilies : List String := ["early failure any", "late failure any"]

/-- Reads the text `b` of a family within `maxDepth`: it reads unless the family is one of those refused, and when it
is at the depth limit, it is refused one level under it. For a `canonical` family, the canonical text of the value
read, which the canonical check compares with `b`, reads back as that value, and is canonical: the text it compares
with is itself. -/
def checkFamily (name : String) (canonical : Bool) (maxDepth : Nat) (b : ByteArray) : IO Unit := do
  let meant : Bool := !refusedFamilies.any (name.startsWith ·)
  let read := (Value.reader maxDepth).run b
  if read.isOk != meant then
    throw (IO.userError s!"read {name}: {if meant then "refused" else "read"}, but its text is \
      {if meant then "" else "not "}meant to be read")
  if let .ok v := read then
    if canonical then
      let text := v.render
      unless match (Value.reader maxDepth).run text.toUTF8 with
          | .ok w => w == v && w.render == text
          | .error _ => false do
        throw (IO.userError s!"read {name}: the canonical text of its value does not read back as it")
  if name.startsWith "depth at limit" && maxDepth > 0 then
    if ((Value.reader (maxDepth - 1)).run b).isOk then
      throw (IO.userError s!"read {name}: read one level under its depth")

def inputsAt (n : Nat) : List (String × Bool × Nat × String) :=
  let ints := "[" ++ String.join (List.replicate n "1,") ++ "1]"
  let strs := "\"" ++ String.join (List.replicate (n / 4) "ab\\né\\u0001") ++ "\""
  let deep := String.ofList (List.replicate (n / 5) '[') ++ "1" ++ String.ofList (List.replicate (n / 5) ']')
  let sorted := "{" ++ ",".intercalate ((List.range (3 * n / 10)).map keyed) ++ "}"
  let unsorted := "{" ++ ",".intercalate ((List.range (3 * n / 10)).reverse.map keyed) ++ "}"
  let bigInt := String.ofList ('1' :: List.replicate n '7')
  let bigDecimal := "1." ++ String.ofList (List.replicate n '3') ++ "1"
  let decimals := "[" ++ ",".intercalate (List.replicate (n / 10) "2.25e40") ++ "]"
  let canonicalStrs := "\"" ++ String.join (List.replicate (n / 4) "ab\\né\\u0001") ++ "\""
  let early := String.ofList (List.replicate (2 * n) '[')
  let late := ints ++ "x"
  [("ints any", false, 10, ints), ("ints canonical", true, 10, ints), ("strings any", false, 10, strs),
    ("deep any", false, 3 * n / 10, deep), ("deep canonical", true, 3 * n / 10, deep),
    ("sorted table any", false, 10, sorted), ("sorted table canonical", true, 10, sorted),
    ("unsorted table any", false, 10, unsorted), ("big integer any", false, 10, bigInt),
    ("big integer canonical", true, 10, bigInt), ("big decimal any", false, 10, bigDecimal),
    ("big decimal canonical", true, 10, bigDecimal), ("decimals any", false, 10, decimals),
    ("decimals canonical", true, 10, decimals), ("strings canonical", true, 10, canonicalStrs),
    ("early failure any", false, 1000, early), ("late failure any", false, 10, late)] ++ adversarialAt n

def familyInputs : List (String × Bool × Nat × String) :=
  [(250000, inputsAt 250000), (10, inputsAt 10), (0, inputsAt 0)].flatMap fun (n, inputs) =>
    inputs.map fun (name, canonical, maxDepth, text) => (s!"{name} at {n}", canonical, maxDepth, text)

def streamInputs : List (String × Nat × Nat × String) :=
  [(1000, 100), (10, 10), (0, 1)].flatMap fun (n, lines) =>
    ((inputsAt n).filter (!·.2.1)).map fun (name, _, maxDepth, text) => (s!"{name} at {n}, {lines} texts", maxDepth, lines, text)

@[tests] def familiesRead : IO Unit := do
  for (name, canonical, maxDepth, text) in familyInputs do
    checkFamily name canonical maxDepth text.toUTF8

/-- A framed reader fed `n` copies of a text, each framed, reads each copy as the text alone. -/
@[tests] def streamsReadEachPart : IO Unit := do
  for (name, maxDepth, n, text) in streamInputs do
    let alone := ((Value.reader maxDepth).run text.toUTF8).mapError FrameError.refused
    let lines := (Value.reader maxDepth).lines
    let (s, outs) := lines.feed lines.start (String.join (List.replicate n (text ++ "\n"))).toUTF8
    unless outs.toList == List.replicate n alone && (lines.finish s).isNone do
      throw (IO.userError s!"stream {name}: the lines are not read as each line alone")
    let seq := (Value.reader maxDepth).seq
    let (s, outs) := seq.feed seq.start (String.join (List.replicate n ("\x1e" ++ text ++ "\n"))).toUTF8
    unless outs.toList ++ (seq.finish s).toList == List.replicate n alone do
      throw (IO.userError s!"stream {name}: the elements are not read as each element alone")

def longLine (n : Nat) (bad : Nat := n) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 3)
  b := b.push 34
  for i in [0:n] do
    b := b.push (if i == bad then 1 else 97)
  b := b.push 34
  return b.push 10

def manyParts (n : Nat) (part : ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (part.size * n)
  for _ in [0:n] do
    b := b ++ part
  return b

def isOne : Except (FrameError ReadError) Value → Bool
  | .ok (.integer 1) => true
  | _ => false

/-! The scale tests read through these functions, each called once on its bytes: written inline on bytes that are
a closed term, the compiler may copy the reading into the loop that checks its parts, and read again for each part. -/

/-- The parts of `b` that the line reader of `Value.reader` yields, within depth 10. -/
def valueLines (b : ByteArray) : Array (Except (FrameError ReadError) Value) := (Value.reader 10).lines.run b

/-- The parts of `b` that the reader of sequences of `Value.reader` yields, within depth 10. -/
def valueSeq (b : ByteArray) : Array (Except (FrameError ReadError) Value) := (Value.reader 10).seq.run b

/-- The lines of `b` decoded as strings, within depth 10. -/
def stringLines (b : ByteArray) : Array (Except (FrameError DecodeError) String) :=
  ((Value.reader 10).decode (α := String)).lines.run b

/-- The lines of `b` decoded as natural numbers, within depth 10. -/
def natLines (b : ByteArray) : Array (Except (FrameError DecodeError) Nat) :=
  ((Value.reader 10).decode (α := Nat)).lines.run b

/-- The elements of `b` decoded as natural numbers, within depth 10. -/
def natSeq (b : ByteArray) : Array (Except (FrameError DecodeError) Nat) :=
  ((Value.reader 10).decode (α := Nat)).seq.run b

/-- Whether there are `m` parts, each of which `ok` accepts. -/
def allOf {α : Type} (parts : Array α) (m : Nat) (ok : α → Bool) : Bool := parts.size == m && parts.all ok

def isNatOne : Except (FrameError DecodeError) Nat → Bool
  | .ok 1 => true
  | _ => false

@[tests] def linesReadAtScale : IO Unit := do
  let n := 24 * 1024 * 1024
  let long := longLine n
  let readLong : Bool := match valueLines long with
    | #[.ok (.string s)] => s.utf8ByteSize == n
    | _ => false
  unless readLong do throw (IO.userError "lines: a line of 24 MiB is not read")
  let decodedLong : Bool := match stringLines long with
    | #[.ok s] => s.utf8ByteSize == n
    | _ => false
  unless decodedLong do throw (IO.userError "decode lines: a line of 24 MiB is not read")
  match valueLines (longLine n (n - 5)) with
  | #[.error (.refused e)] =>
    unless e.offset == n - 4 do throw (IO.userError s!"lines: a long line fails at {e.offset}, not {n - 4}")
  | _ => throw (IO.userError "lines: a long line with a control character is not refused at it")
  match valueLines (long.extract 0 (long.size - 1)) with
  | #[.error .unended] => pure ()
  | _ => throw (IO.userError "lines: a last line without a line feed is read")
  let m := 4 * 1024 * 1024
  let many := manyParts m "1\n".toUTF8
  unless allOf (valueLines many) m isOne do throw (IO.userError "lines: 4 Mi lines are not read")
  unless allOf (natLines many) m isNatOne do throw (IO.userError "decode lines: 4 Mi lines are not read")

@[tests] def seqReadAtScale : IO Unit := do
  let n := 24 * 1024 * 1024
  let long := ByteArray.mk #[30] ++ longLine n
  let readLong : Bool := match valueSeq long with
    | #[.ok (.string s)] => s.utf8ByteSize == n
    | _ => false
  unless readLong do throw (IO.userError "seq: an element of 24 MiB is not read")
  match valueSeq (ByteArray.mk #[30] ++ longLine n (n - 5)) with
  | #[.error (.refused e)] =>
    unless e.offset == n - 4 do throw (IO.userError s!"seq: a long element fails at {e.offset}, not {n - 4}")
  | _ => throw (IO.userError "seq: a long element with a control character is not refused at it")
  match valueSeq (long.extract 0 (long.size - 1)) with
  | #[.error .unended] => pure ()
  | _ => throw (IO.userError "seq: an element without a line feed is read")
  let m := 4 * 1024 * 1024
  let many := manyParts m "\x1e1\n".toUTF8
  unless allOf (valueSeq many) m isOne do throw (IO.userError "seq: 4 Mi elements are not read")
  unless allOf (natSeq many) m isNatOne do throw (IO.userError "decode seq: 4 Mi elements are not read")
