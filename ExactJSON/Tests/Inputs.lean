module

public import ExactJSON.Read
public import ExactJSON.Framing
public import ExactJSON.Codec
public import ExactJSON.Write
public import SoftwareChallenge.Tests
meta import SoftwareChallenge

public section

open ExactJSON

def keyed (i : Nat) : String := "\"k" ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def canonText (t : String) : String :=
  match Value.read 100000000 t.toUTF8 with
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

def checkFamily (name : String) (canonical : Bool) (maxDepth : Nat) (b : ByteArray) : IO Unit := do
  let read := if canonical then Value.readCanonical else Value.read
  let meant : Bool := if canonical then
      match Value.read maxDepth b with
      | .ok v => v.render.toUTF8.data == b.data
      | .error _ => false
    else !refusedFamilies.any (name.startsWith ·)
  if (read maxDepth b).isOk != meant then
    throw (IO.userError s!"read {name}: {if meant then "refused" else "read"}, but its text is \
      {if meant then "" else "not "}meant to be read")
  if name.startsWith "depth at limit" && maxDepth > 0 then
    if (read (maxDepth - 1) b).isOk then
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

def streamInputs : List (String × Nat × String) :=
  [(1000, 100), (10, 10), (0, 1)].flatMap fun (n, lines) =>
    ((inputsAt n).filter (!·.2.1)).map fun (name, _, maxDepth, text) =>
      (s!"{name} at {n}, {lines} lines", maxDepth, String.join (List.replicate lines (text ++ "\n")))

def shown : Except ReadError Value → String
  | .ok v => v.render
  | .error e => e.text

@[tests] def familiesRead : IO Unit := do
  for (name, canonical, maxDepth, text) in familyInputs do
    checkFamily name canonical maxDepth text.toUTF8

@[tests] def streamsReadEachLine : IO Unit := do
  for (name, maxDepth, text) in streamInputs do
    let r := (Value.reader maxDepth).lines
    let (s, outs) := r.feed r.start text.toUTF8
    let alone := (text.splitOn "\n").dropLast.map fun l => shown (Value.read maxDepth l.toUTF8)
    unless outs.toList.map shown == alone && (r.finish s).isNone do
      throw (IO.userError s!"stream {name}: the lines are not read as each line alone")

def longLine (n : Nat) (bad : Nat := n) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 3)
  b := b.push 34
  for i in [0:n] do
    b := b.push (if i == bad then 1 else 97)
  b := b.push 34
  return b.push 10

def shortLines (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (2 * n)
  for _ in [0:n] do
    b := (b.push 49).push 10
  return b

@[tests] def linesReadAtScale : IO Unit := do
  let n := 24 * 1024 * 1024
  let long := longLine n
  let readLong : Bool := match Value.readLines 10 long with
    | .ok vs => vs.size == 1
    | .error _ => false
  unless readLong do throw (IO.userError "readLines: a line of 24 MiB is not read")
  let decodedLong : Bool := match decodeLines (α := String) 10 long with
    | .ok ss => ss.size == 1 && ss[0]!.utf8ByteSize == n
    | .error _ => false
  unless decodedLong do throw (IO.userError "decodeLines: a line of 24 MiB is not read")
  match Value.readLines 10 (longLine n (n - 5)) with
  | .error (.line 0 e) =>
    unless e.offset == n - 4 do throw (IO.userError s!"readLines: a long line fails at {e.offset}, not {n - 4}")
  | _ => throw (IO.userError "readLines: a long line with a control character is not refused at it")
  match Value.readLines 10 (long.extract 0 (long.size - 1)) with
  | .error .unended => pure ()
  | _ => throw (IO.userError "readLines: a last line without a line feed is read")
  let m := 4 * 1024 * 1024
  let many := shortLines m
  let readMany : Bool := match Value.readLines 10 many with
    | .ok vs => vs.size == m && vs.all (· == .integer 1)
    | .error _ => false
  unless readMany do throw (IO.userError "readLines: 4 Mi lines are not read")
  let decodedMany : Bool := match decodeLines (α := Nat) 10 many with
    | .ok ns => ns.size == m && ns.all (· == 1)
    | .error _ => false
  unless decodedMany do throw (IO.userError "decodeLines: 4 Mi lines are not read")
