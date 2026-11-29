module

public import ExactJSON.Native
public import ExactJSON.Read
public import ExactJSON.NativeExports
meta import SoftwareChallenge

public section

open ExactJSON

def work (n : Nat) : Nat := (n + 1) * (Nat.log2 (n + 1) + 1) ^ 2

def keyed (i : Nat) : String := "\"k" ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def inputsAt (n : Nat) : List (String × Spelling × Nat × String) :=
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
  [("ints any", .any, 10, ints), ("ints canonical", .canonical, 10, ints), ("strings any", .any, 10, strs),
    ("deep any", .any, 3 * n / 10, deep), ("deep canonical", .canonical, 3 * n / 10, deep),
    ("sorted table any", .any, 10, sorted), ("sorted table canonical", .canonical, 10, sorted),
    ("unsorted table any", .any, 10, unsorted), ("big integer any", .any, 10, bigInt),
    ("big integer canonical", .canonical, 10, bigInt), ("big decimal any", .any, 10, bigDecimal),
    ("big decimal canonical", .canonical, 10, bigDecimal), ("decimals any", .any, 10, decimals),
    ("decimals canonical", .canonical, 10, decimals), ("strings canonical", .canonical, 10, canonicalStrs),
    ("early failure any", .any, 1000, early), ("late failure any", .any, 10, late)]

def timingInputs : List (String × Spelling × Nat × String) := inputsAt 1000000

def countInputs : List (String × Spelling × Nat × String) :=
  [(1000000, timingInputs), (10, inputsAt 10), (0, inputsAt 0)].flatMap fun (n, inputs) =>
    inputs.map fun (name, sp, maxDepth, text) => (s!"{name} at {n}", sp, maxDepth, text)

def streamInputs : List (String × Spelling × Nat × String) :=
  [(1000, 1000), (10, 10), (0, 1)].flatMap fun (n, lines) => (inputsAt n).map fun (name, sp, maxDepth, text) =>
    (s!"{name} at {n}, {lines} lines", sp, maxDepth, String.join (List.replicate lines (text ++ "\n")))

def withinBound (what name : String) (size count : Nat) : IO Unit := do
  IO.println s!"{what} {name}: {size} bytes, {count} instructions, {count / work size} per unit"
  unless count ≤ Native.instructionBound size do
    throw (IO.userError s!"{what} {name}: {count} instructions, over the bound of {Native.instructionBound size}")

@[tests ExactJSON.Native.read_time] def readTimeWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in timingInputs do
    let b := text.toUTF8
    let t := Native.readNanos sp maxDepth b
    IO.println s!"{name}: {b.size} bytes, {t / 1000000} ms, {t * 1000 / work b.size} ps per unit"
    unless t ≤ Native.timeBound b.size do
      throw (IO.userError s!"{name}: {t} ns, over the bound of {Native.timeBound b.size} ns")

@[tests ExactJSON.Native.read_instructions] def readInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    let b := text.toUTF8
    withinBound "read" name b.size (Native.readInstructions sp maxDepth b)

@[tests ExactJSON.Native.render_instructions] def renderInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    if let .ok v := Value.read sp maxDepth text.toUTF8 then
      withinBound "render" name v.render.utf8ByteSize (Native.renderInstructions v)

@[tests ExactJSON.Native.stream_instructions] def streamInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in streamInputs do
    let b := text.toUTF8
    withinBound "stream" name b.size (Native.streamInstructions sp maxDepth b)

def readBaseline : List (String × Nat) := [
  ("ints any at 1000000", 1580711685),
  ("ints canonical at 1000000", 3205166997),
  ("strings any at 1000000", 588032476),
  ("deep any at 1000000", 206948657),
  ("deep canonical at 1000000", 205742104),
  ("sorted table any at 1000000", 3091303294),
  ("sorted table canonical at 1000000", 2354056501),
  ("unsorted table any at 1000000", 3878769423),
  ("big integer any at 1000000", 4923046815),
  ("big integer canonical at 1000000", 9283559336),
  ("big decimal any at 1000000", 5892601069),
  ("big decimal canonical at 1000000", 10248263773),
  ("decimals any at 1000000", 1250844619),
  ("decimals canonical at 1000000", 1812026841),
  ("strings canonical at 1000000", 711025920),
  ("early failure any at 1000000", 336823),
  ("late failure any at 1000000", 1641178955),
  ("ints any at 10", 20275),
  ("ints canonical at 10", 36205),
  ("strings any at 10", 6929),
  ("deep any at 10", 3969),
  ("deep canonical at 10", 5563),
  ("sorted table any at 10", 15673),
  ("sorted table canonical at 10", 23097),
  ("unsorted table any at 10", 16945),
  ("big integer any at 10", 10430),
  ("big integer canonical at 10", 15221),
  ("big decimal any at 10", 25722),
  ("big decimal canonical at 10", 31575),
  ("decimals any at 10", 13784),
  ("decimals canonical at 10", 19336),
  ("strings canonical at 10", 7908),
  ("early failure any at 10", 7567),
  ("late failure any at 10", 19044),
  ("ints any at 0", 2961),
  ("ints canonical at 0", 4560),
  ("strings any at 0", 2000),
  ("deep any at 0", 1940),
  ("deep canonical at 0", 3546),
  ("sorted table any at 0", 1641),
  ("sorted table canonical at 0", 1628),
  ("unsorted table any at 0", 1641),
  ("big integer any at 0", 1940),
  ("big integer canonical at 0", 3546),
  ("big decimal any at 0", 7987),
  ("big decimal canonical at 0", 11088),
  ("decimals any at 0", 1632),
  ("decimals canonical at 0", 1626),
  ("strings canonical at 0", 1997),
  ("early failure any at 0", 706),
  ("late failure any at 0", 2973)]

def renderBaseline : List (String × Nat) := [
  ("ints any at 1000000", 707149938),
  ("ints canonical at 1000000", 706965089),
  ("strings any at 1000000", 171496692),
  ("deep any at 1000000", 38866210),
  ("deep canonical at 1000000", 38866414),
  ("sorted table any at 1000000", 399122873),
  ("sorted table canonical at 1000000", 399122299),
  ("unsorted table any at 1000000", 399137035),
  ("big integer any at 1000000", 4278423299),
  ("big integer canonical at 1000000", 4278248537),
  ("big decimal any at 1000000", 4289223056),
  ("big decimal canonical at 1000000", 4289074304),
  ("decimals any at 1000000", 387307379),
  ("decimals canonical at 1000000", 387314116),
  ("strings canonical at 1000000", 171480165),
  ("ints any at 10", 11626),
  ("ints canonical at 10", 8132),
  ("strings any at 10", 1833),
  ("deep any at 10", 1108),
  ("deep canonical at 10", 1107),
  ("sorted table any at 10", 4424),
  ("sorted table canonical at 10", 4423),
  ("unsorted table any at 10", 4423),
  ("big integer any at 10", 3102),
  ("big integer canonical at 10", 3102),
  ("big decimal any at 10", 4108),
  ("big decimal canonical at 10", 4108),
  ("decimals any at 10", 4197),
  ("decimals canonical at 10", 4197),
  ("strings canonical at 10", 1833),
  ("ints any at 0", 913),
  ("ints canonical at 0", 913),
  ("strings any at 0", 241),
  ("deep any at 0", 678),
  ("deep canonical at 0", 678),
  ("sorted table any at 0", 239),
  ("sorted table canonical at 0", 239),
  ("unsorted table any at 0", 239),
  ("big integer any at 0", 678),
  ("big integer canonical at 0", 678),
  ("big decimal any at 0", 1880),
  ("big decimal canonical at 0", 1880),
  ("decimals any at 0", 245),
  ("decimals canonical at 0", 245),
  ("strings canonical at 0", 241)]

def streamBaseline : List (String × Nat) := [
  ("ints any at 1000, 1000 lines", 2209396874),
  ("ints canonical at 1000, 1000 lines", 3823796486),
  ("strings any at 1000, 1000 lines", 637267726),
  ("deep any at 1000, 1000 lines", 329792164),
  ("deep canonical at 1000, 1000 lines", 330167213),
  ("sorted table any at 1000, 1000 lines", 2778542838),
  ("sorted table canonical at 1000, 1000 lines", 2708846885),
  ("unsorted table any at 1000, 1000 lines", 3178556413),
  ("big integer any at 1000, 1000 lines", 3769826823),
  ("big integer canonical at 1000, 1000 lines", 6976094634),
  ("big decimal any at 1000, 1000 lines", 3961115363),
  ("big decimal canonical at 1000, 1000 lines", 7071469884),
  ("decimals any at 1000, 1000 lines", 1519866794),
  ("decimals canonical at 1000, 1000 lines", 2134654716),
  ("strings canonical at 1000, 1000 lines", 760262759),
  ("early failure any at 1000, 1000 lines", 509868110),
  ("late failure any at 1000, 1000 lines", 2250570350),
  ("ints any at 10, 10 lines", 265394),
  ("ints canonical at 10, 10 lines", 435239),
  ("strings any at 10, 10 lines", 84679),
  ("deep any at 10, 10 lines", 56240),
  ("deep canonical at 10, 10 lines", 72281),
  ("sorted table any at 10, 10 lines", 200227),
  ("sorted table canonical at 10, 10 lines", 270416),
  ("unsorted table any at 10, 10 lines", 213103),
  ("big integer any at 10, 10 lines", 131318),
  ("big integer canonical at 10, 10 lines", 192290),
  ("big decimal any at 10, 10 lines", 297149),
  ("big decimal canonical at 10, 10 lines", 362509),
  ("decimals any at 10, 10 lines", 169240),
  ("decimals canonical at 10, 10 lines", 230743),
  ("strings canonical at 10, 10 lines", 90295),
  ("early failure any at 10, 10 lines", 111695),
  ("late failure any at 10, 10 lines", 268939),
  ("ints any at 0, 1 lines", 4321),
  ("ints canonical at 0, 1 lines", 5923),
  ("strings any at 0, 1 lines", 3059),
  ("deep any at 0, 1 lines", 2870),
  ("deep canonical at 0, 1 lines", 4476),
  ("sorted table any at 0, 1 lines", 2740),
  ("sorted table canonical at 0, 1 lines", 2728),
  ("unsorted table any at 0, 1 lines", 2740),
  ("big integer any at 0, 1 lines", 2870),
  ("big integer canonical at 0, 1 lines", 4476),
  ("big decimal any at 0, 1 lines", 9335),
  ("big decimal canonical at 0, 1 lines", 12694),
  ("decimals any at 0, 1 lines", 2726),
  ("decimals canonical at 0, 1 lines", 2720),
  ("strings canonical at 0, 1 lines", 3056),
  ("early failure any at 0, 1 lines", 805),
  ("late failure any at 0, 1 lines", 4742)]

def againstBaseline (what name : String) (baseline : List (String × Nat)) (count : Nat) : IO Unit := do
  match baseline.lookup name with
  | none => throw (IO.userError s!"{what} {name}: no baseline count")
  | some base =>
    IO.println s!"{what} {name}: {count} instructions, {count * 1000 / base}‰ of its baseline {base}"
    unless count ≤ base * 105 / 100 + 20000 do
      throw (IO.userError s!"{what} {name}: {count} instructions, more than 5% and 20000 over its baseline {base}")

@[tests ExactJSON.Native.read_instructions] def readInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    againstBaseline "read" name readBaseline (Native.readInstructions sp maxDepth text.toUTF8)

@[tests ExactJSON.Native.render_instructions] def renderInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    if let .ok v := Value.read sp maxDepth text.toUTF8 then
      againstBaseline "render" name renderBaseline (Native.renderInstructions v)

@[tests ExactJSON.Native.stream_instructions] def streamInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in streamInputs do
    againstBaseline "stream" name streamBaseline (Native.streamInstructions sp maxDepth text.toUTF8)
