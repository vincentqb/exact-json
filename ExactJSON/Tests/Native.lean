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
  ("ints any at 1000000", 1580951248),
  ("ints canonical at 1000000", 3205233094),
  ("strings any at 1000000", 584784350),
  ("deep any at 1000000", 206895500),
  ("deep canonical at 1000000", 205743854),
  ("sorted table any at 1000000", 3168387759),
  ("sorted table canonical at 1000000", 2390694897),
  ("unsorted table any at 1000000", 3955750704),
  ("big integer any at 1000000", 4923022958),
  ("big integer canonical at 1000000", 9282806914),
  ("big decimal any at 1000000", 5892402340),
  ("big decimal canonical at 1000000", 10247343303),
  ("decimals any at 1000000", 1250885805),
  ("decimals canonical at 1000000", 1811875337),
  ("strings canonical at 1000000", 689279902),
  ("early failure any at 1000000", 336907),
  ("late failure any at 1000000", 1641026276),
  ("ints any at 10", 20483),
  ("ints canonical at 10", 36384),
  ("strings any at 10", 7156),
  ("deep any at 10", 4149),
  ("deep canonical at 10", 5744),
  ("sorted table any at 10", 16600),
  ("sorted table canonical at 10", 23761),
  ("unsorted table any at 10", 17872),
  ("big integer any at 10", 10613),
  ("big integer canonical at 10", 15402),
  ("big decimal any at 10", 25824),
  ("big decimal canonical at 10", 31753),
  ("decimals any at 10", 13965),
  ("decimals canonical at 10", 19592),
  ("strings canonical at 10", 7992),
  ("early failure any at 10", 7748),
  ("late failure any at 10", 19127),
  ("ints any at 0", 3141),
  ("ints canonical at 0", 4741),
  ("strings any at 0", 2259),
  ("deep any at 0", 2121),
  ("deep canonical at 0", 3727),
  ("sorted table any at 0", 1822),
  ("sorted table canonical at 0", 1809),
  ("unsorted table any at 0", 1822),
  ("big integer any at 0", 2121),
  ("big integer canonical at 0", 3728),
  ("big decimal any at 0", 8169),
  ("big decimal canonical at 0", 11270),
  ("decimals any at 0", 1814),
  ("decimals canonical at 0", 1807),
  ("strings canonical at 0", 2255),
  ("early failure any at 0", 796),
  ("late failure any at 0", 3057)]

def renderBaseline : List (String × Nat) := [
  ("ints any at 1000000", 707110912),
  ("ints canonical at 1000000", 707110759),
  ("strings any at 1000000", 171482832),
  ("deep any at 1000000", 38856930),
  ("deep canonical at 1000000", 38882169),
  ("sorted table any at 1000000", 399224492),
  ("sorted table canonical at 1000000", 399134622),
  ("unsorted table any at 1000000", 399138308),
  ("big integer any at 1000000", 4277394237),
  ("big integer canonical at 1000000", 4277467005),
  ("big decimal any at 1000000", 4288159585),
  ("big decimal canonical at 1000000", 4288348947),
  ("decimals any at 1000000", 387303378),
  ("decimals canonical at 1000000", 387312976),
  ("strings canonical at 1000000", 171482730),
  ("ints any at 10", 8132),
  ("ints canonical at 10", 8132),
  ("strings any at 10", 1833),
  ("deep any at 10", 1107),
  ("deep canonical at 10", 1107),
  ("sorted table any at 10", 4423),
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
  ("ints any at 1000, 1000 lines", 2690171043),
  ("ints canonical at 1000, 1000 lines", 4304712221),
  ("strings any at 1000, 1000 lines", 2923908089),
  ("deep any at 1000, 1000 lines", 426687645),
  ("deep canonical at 1000, 1000 lines", 427024163),
  ("sorted table any at 1000, 1000 lines", 4763517198),
  ("sorted table canonical at 1000, 1000 lines", 4948836020),
  ("unsorted table any at 1000, 1000 lines", 5163111345),
  ("big integer any at 1000, 1000 lines", 4009422947),
  ("big integer canonical at 1000, 1000 lines", 7216257043),
  ("big decimal any at 1000, 1000 lines", 4201001931),
  ("big decimal canonical at 1000, 1000 lines", 7313551440),
  ("decimals any at 1000, 1000 lines", 1714160161),
  ("decimals canonical at 1000, 1000 lines", 2329012827),
  ("strings canonical at 1000, 1000 lines", 3016196443),
  ("early failure any at 1000, 1000 lines", 811243411),
  ("late failure any at 1000, 1000 lines", 2730900470),
  ("ints any at 10, 10 lines", 308595),
  ("ints canonical at 10, 10 lines", 481372),
  ("strings any at 10, 10 lines", 239265),
  ("deep any at 10, 10 lines", 58847),
  ("deep canonical at 10, 10 lines", 74930),
  ("sorted table any at 10, 10 lines", 393847),
  ("sorted table canonical at 10, 10 lines", 479643),
  ("unsorted table any at 10, 10 lines", 406492),
  ("big integer any at 10, 10 lines", 155283),
  ("big integer canonical at 10, 10 lines", 209852),
  ("big decimal any at 10, 10 lines", 319186),
  ("big decimal canonical at 10, 10 lines", 384401),
  ("decimals any at 10, 10 lines", 181677),
  ("decimals canonical at 10, 10 lines", 242895),
  ("strings canonical at 10, 10 lines", 242663),
  ("early failure any at 10, 10 lines", 150424),
  ("late failure any at 10, 10 lines", 317176),
  ("ints any at 0, 1 lines", 4115),
  ("ints canonical at 0, 1 lines", 5717),
  ("strings any at 0, 1 lines", 2040),
  ("deep any at 0, 1 lines", 2185),
  ("deep canonical at 0, 1 lines", 3791),
  ("sorted table any at 0, 1 lines", 2294),
  ("sorted table canonical at 0, 1 lines", 2281),
  ("unsorted table any at 0, 1 lines", 2294),
  ("big integer any at 0, 1 lines", 2185),
  ("big integer canonical at 0, 1 lines", 3791),
  ("big decimal any at 0, 1 lines", 9129),
  ("big decimal canonical at 0, 1 lines", 12488),
  ("decimals any at 0, 1 lines", 2280),
  ("decimals canonical at 0, 1 lines", 2274),
  ("strings canonical at 0, 1 lines", 2037),
  ("early failure any at 0, 1 lines", 692),
  ("late failure any at 0, 1 lines", 4798)]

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
