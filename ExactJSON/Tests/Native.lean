module

public import ExactJSON.Native
public import ExactJSON.Read
public import ExactJSON.NativeExports
public import ExactJSON.Write
public import SoftwareChallenge.Tests
meta import SoftwareChallenge

public section

open ExactJSON

def timeUnit (n : Nat) : Nat := (n + 1) * (Nat.log2 (n + 1) + 1) ^ 2

def keyed (i : Nat) : String := "\"k" ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def canonText (t : String) : String :=
  match Value.read .any 100000000 t.toUTF8 with
  | .ok v => v.render
  | .error _ => t

def prefixKey (pre : String) (i : Nat) : String :=
  "\"" ++ pre ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def adversarialAt (n : Nat) : List (String × Spelling × Nat × String) :=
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
  [("shared prefix sorted any", .any, 10, prefixSorted),
    ("shared prefix sorted canonical", .canonical, 10, prefixSorted),
    ("shared prefix reversed any", .any, 10, prefixReversed),
    ("shared prefix reversed canonical", .canonical, 10, prefixReversed),
    ("tiny tables any", .any, 10, tiny), ("tiny tables canonical", .canonical, 10, tiny),
    ("escapes any", .any, 10, escapes), ("escapes canonical", .canonical, 10, escapes),
    ("surrogate escapes any", .any, 10, surrogates),
    ("raw 4-byte any", .any, 10, raw4), ("raw 4-byte canonical", .canonical, 10, raw4),
    ("depth at limit any", .any, limit, atLimit), ("depth at limit canonical", .canonical, limit, atLimit),
    ("whitespace any", .any, 10, spaced),
    ("short numbers any", .any, 10, numbers), ("short numbers canonical", .canonical, 10, canonText numbers)]

def acceptedFamilies : List String :=
  ["shared prefix sorted any", "shared prefix sorted canonical", "shared prefix reversed any", "tiny tables any",
    "tiny tables canonical", "escapes any", "escapes canonical", "surrogate escapes any", "raw 4-byte any",
    "raw 4-byte canonical", "depth at limit any", "depth at limit canonical", "whitespace any", "short numbers any",
    "short numbers canonical"]

def checkFamily (name : String) (sp : Spelling) (maxDepth : Nat) (b : ByteArray) : IO Unit := do
  if acceptedFamilies.any (name.startsWith ·) then
    unless (Value.read sp maxDepth b).isOk do
      throw (IO.userError s!"read {name}: refused, but its family is meant to be read")
  if name.startsWith "depth at limit" && maxDepth > 0 then
    if (Value.read sp (maxDepth - 1) b).isOk then
      throw (IO.userError s!"read {name}: read one level under its depth")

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
    ("early failure any", .any, 1000, early), ("late failure any", .any, 10, late)] ++ adversarialAt n

def timingInputs : List (String × Spelling × Nat × String) := inputsAt 1000000

def countInputs : List (String × Spelling × Nat × String) :=
  [(1000000, timingInputs), (250000, inputsAt 250000), (10, inputsAt 10), (0, inputsAt 0)].flatMap fun (n, inputs) =>
    inputs.map fun (name, sp, maxDepth, text) => (s!"{name} at {n}", sp, maxDepth, text)

def streamInputs : List (String × Spelling × Nat × String) :=
  [(1000, 1000), (10, 10), (0, 1)].flatMap fun (n, lines) => (inputsAt n).map fun (name, sp, maxDepth, text) =>
    (s!"{name} at {n}, {lines} lines", sp, maxDepth, String.join (List.replicate lines (text ++ "\n")))

def report (what name : String) (size w count : Nat) : IO Unit :=
  IO.println s!"{what} {name}: {size} bytes, work {w}, {count} instructions, {count * 1000 / max w 1}‰ of work"

@[tests] def readTimeWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in timingInputs do
    let b := text.toUTF8
    let t := Native.readNanos sp maxDepth b
    IO.println s!"{name}: {b.size} bytes, {t / 1000000} ms, {t * 1000 / timeUnit b.size} ps per unit"
    SoftwareChallenge.holds (Native.read_time sp maxDepth b)
      s!"{name}: reading in {t} ns, within the bound of {Native.timeBound b.size} ns,"

@[tests] def readInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    let b := text.toUTF8
    checkFamily name sp maxDepth b
    let count := Native.readInstructions sp maxDepth b
    report "read" name b.size (Native.work b) count
    SoftwareChallenge.holds (Native.read_instructions sp maxDepth b)
      s!"read {name}: {count} instructions, within the bound of {Native.workBound (Native.work b)},"

@[tests] def renderInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    if let .ok v := Value.read sp maxDepth text.toUTF8 then
      let out := (write v).toUTF8
      let count := Native.renderInstructions v
      report "render" name out.size (Native.work out) count
      SoftwareChallenge.holds (Native.render_instructions v)
        s!"render {name}: {count} instructions, within the bound of {Native.workBound (Native.work out)},"

@[tests] def streamInstructionsWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in streamInputs do
    let b := text.toUTF8
    let count := Native.streamInstructions sp maxDepth b
    report "stream" name b.size (Native.lineWork b) count
    SoftwareChallenge.holds (Native.stream_instructions sp maxDepth b)
      s!"stream {name}: {count} instructions, within the bound of {Native.workBound (Native.lineWork b)},"

def readBaseline : List (String × Nat) := [
  ("ints any at 1000000", 1580711685),
  ("ints canonical at 1000000", 3205166997),
  ("strings any at 1000000", 588032476),
  ("deep any at 1000000", 206948657),
  ("deep canonical at 1000000", 205742104),
  ("sorted table any at 1000000", 3091303294),
  ("sorted table canonical at 1000000", 2354056501),
  ("unsorted table any at 1000000", 3878769423),
  ("big integer any at 1000000", 5224501410),
  ("big integer canonical at 1000000", 10208590916),
  ("big decimal any at 1000000", 6590290549),
  ("big decimal canonical at 1000000", 11569832275),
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
  ("late failure any at 0", 2973),
  ("shared prefix sorted any at 1000000", 135457090),
  ("shared prefix sorted canonical at 1000000", 308241895),
  ("shared prefix reversed any at 1000000", 145784300),
  ("shared prefix reversed canonical at 1000000", 94163),
  ("tiny tables any at 1000000", 631358419),
  ("tiny tables canonical at 1000000", 818568575),
  ("escapes any at 1000000", 135217512),
  ("escapes canonical at 1000000", 165992566),
  ("surrogate escapes any at 1000000", 192421388),
  ("raw 4-byte any at 1000000", 574410244),
  ("raw 4-byte canonical at 1000000", 592168848),
  ("depth at limit any at 1000000", 206959489),
  ("depth at limit canonical at 1000000", 205720997),
  ("whitespace any at 1000000", 164499816),
  ("short numbers any at 1000000", 1327089603),
  ("short numbers canonical at 1000000", 2788919607),
  ("shared prefix sorted any at 10", 1641),
  ("shared prefix sorted canonical at 10", 1628),
  ("shared prefix reversed any at 10", 1641),
  ("shared prefix reversed canonical at 10", 1628),
  ("tiny tables any at 10", 6324),
  ("tiny tables canonical at 10", 7795),
  ("escapes any at 10", 2000),
  ("escapes canonical at 10", 1997),
  ("surrogate escapes any at 10", 2000),
  ("raw 4-byte any at 10", 6684),
  ("raw 4-byte canonical at 10", 6823),
  ("depth at limit any at 10", 3968),
  ("depth at limit canonical at 10", 5562),
  ("whitespace any at 10", 2960),
  ("short numbers any at 10", 1632),
  ("short numbers canonical at 10", 1626),
  ("shared prefix sorted any at 0", 1641),
  ("shared prefix sorted canonical at 0", 1628),
  ("shared prefix reversed any at 0", 1641),
  ("shared prefix reversed canonical at 0", 1628),
  ("tiny tables any at 0", 1632),
  ("tiny tables canonical at 0", 1626),
  ("escapes any at 0", 2000),
  ("escapes canonical at 0", 1997),
  ("surrogate escapes any at 0", 2000),
  ("raw 4-byte any at 0", 2000),
  ("raw 4-byte canonical at 0", 1997),
  ("depth at limit any at 0", 1940),
  ("depth at limit canonical at 0", 3546),
  ("whitespace any at 0", 2960),
  ("short numbers any at 0", 1632),
  ("short numbers canonical at 0", 1626),
  ("ints any at 250000", 395156877),
  ("ints canonical at 250000", 801213017),
  ("strings any at 250000", 147030986),
  ("deep any at 250000", 51704891),
  ("deep canonical at 250000", 51393262),
  ("sorted table any at 250000", 720098038),
  ("sorted table canonical at 250000", 588696146),
  ("unsorted table any at 250000", 897344970),
  ("big integer any at 250000", 1204839585),
  ("big integer canonical at 250000", 2275201991),
  ("big decimal any at 250000", 1429093430),
  ("big decimal canonical at 250000", 2498289081),
  ("decimals any at 250000", 312534096),
  ("decimals canonical at 250000", 452777654),
  ("strings canonical at 250000", 177852126),
  ("early failure any at 250000", 336742),
  ("late failure any at 250000", 410239249),
  ("shared prefix sorted any at 250000", 53319053),
  ("shared prefix sorted canonical at 250000", 89177929),
  ("shared prefix reversed any at 250000", 60988959),
  ("shared prefix reversed canonical at 250000", 32571),
  ("tiny tables any at 250000", 157692864),
  ("tiny tables canonical at 250000", 204471189),
  ("escapes any at 250000", 33822546),
  ("escapes canonical at 250000", 41495366),
  ("surrogate escapes any at 250000", 48105344),
  ("raw 4-byte any at 250000", 143602004),
  ("raw 4-byte canonical at 250000", 148050920),
  ("depth at limit any at 250000", 51705724),
  ("depth at limit canonical at 250000", 51393353),
  ("whitespace any at 250000", 41031402),
  ("short numbers any at 250000", 331620067),
  ("short numbers canonical at 250000", 696958086)]

def renderBaseline : List (String × Nat) := [
  ("ints any at 1000000", 707149938),
  ("ints canonical at 1000000", 706965089),
  ("strings any at 1000000", 171496692),
  ("deep any at 1000000", 38866210),
  ("deep canonical at 1000000", 38866414),
  ("sorted table any at 1000000", 399122873),
  ("sorted table canonical at 1000000", 399122299),
  ("unsorted table any at 1000000", 399137035),
  ("big integer any at 1000000", 4901927035),
  ("big integer canonical at 1000000", 4901973898),
  ("big decimal any at 1000000", 4913180476),
  ("big decimal canonical at 1000000", 4913124161),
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
  ("strings canonical at 0", 241),
  ("shared prefix sorted any at 1000000", 68320633),
  ("shared prefix sorted canonical at 1000000", 68327975),
  ("shared prefix reversed any at 1000000", 68320314),
  ("tiny tables any at 1000000", 132019950),
  ("tiny tables canonical at 1000000", 132027260),
  ("escapes any at 1000000", 51833527),
  ("escapes canonical at 1000000", 51830922),
  ("surrogate escapes any at 1000000", 12464763),
  ("raw 4-byte any at 1000000", 37342317),
  ("raw 4-byte canonical at 1000000", 37339126),
  ("depth at limit any at 1000000", 38866846),
  ("depth at limit canonical at 1000000", 38866292),
  ("whitespace any at 1000000", 35361727),
  ("short numbers any at 1000000", 387458465),
  ("short numbers canonical at 1000000", 387460958),
  ("shared prefix sorted any at 10", 239),
  ("shared prefix sorted canonical at 10", 239),
  ("shared prefix reversed any at 10", 239),
  ("shared prefix reversed canonical at 10", 239),
  ("tiny tables any at 10", 1391),
  ("tiny tables canonical at 10", 1391),
  ("escapes any at 10", 316),
  ("escapes canonical at 10", 241),
  ("surrogate escapes any at 10", 241),
  ("raw 4-byte any at 10", 660),
  ("raw 4-byte canonical at 10", 660),
  ("depth at limit any at 10", 1107),
  ("depth at limit canonical at 10", 1107),
  ("whitespace any at 10", 913),
  ("short numbers any at 10", 245),
  ("short numbers canonical at 10", 245),
  ("shared prefix sorted any at 0", 239),
  ("shared prefix sorted canonical at 0", 239),
  ("shared prefix reversed any at 0", 239),
  ("shared prefix reversed canonical at 0", 239),
  ("tiny tables any at 0", 245),
  ("tiny tables canonical at 0", 245),
  ("escapes any at 0", 241),
  ("escapes canonical at 0", 241),
  ("surrogate escapes any at 0", 241),
  ("raw 4-byte any at 0", 241),
  ("raw 4-byte canonical at 0", 241),
  ("depth at limit any at 0", 678),
  ("depth at limit canonical at 0", 678),
  ("whitespace any at 0", 913),
  ("short numbers any at 0", 245),
  ("short numbers canonical at 0", 245),
  ("ints any at 250000", 176775867),
  ("ints canonical at 250000", 176768809),
  ("strings any at 250000", 42884884),
  ("deep any at 250000", 9737647),
  ("deep canonical at 250000", 9737643),
  ("sorted table any at 250000", 99804840),
  ("sorted table canonical at 250000", 99807880),
  ("unsorted table any at 250000", 99806840),
  ("big integer any at 250000", 1049931001),
  ("big integer canonical at 250000", 1049951546),
  ("big decimal any at 250000", 1052765957),
  ("big decimal canonical at 250000", 1052732875),
  ("decimals any at 250000", 96880878),
  ("decimals canonical at 250000", 96882296),
  ("strings canonical at 250000", 42885667),
  ("shared prefix sorted any at 250000", 18417536),
  ("shared prefix sorted canonical at 250000", 18417343),
  ("shared prefix reversed any at 250000", 18417334),
  ("tiny tables any at 250000", 33022165),
  ("tiny tables canonical at 250000", 33020715),
  ("escapes any at 250000", 12961860),
  ("escapes canonical at 250000", 12955593),
  ("surrogate escapes any at 250000", 3115538),
  ("raw 4-byte any at 250000", 9328341),
  ("raw 4-byte canonical at 250000", 9328304),
  ("depth at limit any at 250000", 9737565),
  ("depth at limit canonical at 250000", 9737547),
  ("whitespace any at 250000", 8845656),
  ("short numbers any at 250000", 96900523),
  ("short numbers canonical at 250000", 96901515)]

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
  ("late failure any at 0, 1 lines", 4742),
  ("shared prefix sorted any at 1000, 1000 lines", 620928322),
  ("shared prefix sorted canonical at 1000, 1000 lines", 685767332),
  ("shared prefix reversed any at 1000, 1000 lines", 702162410),
  ("shared prefix reversed canonical at 1000, 1000 lines", 27720278),
  ("tiny tables any at 1000, 1000 lines", 815746599),
  ("tiny tables canonical at 1000, 1000 lines", 1000828118),
  ("escapes any at 1000, 1000 lines", 152813431),
  ("escapes canonical at 1000, 1000 lines", 183392667),
  ("surrogate escapes any at 1000, 1000 lines", 210037906),
  ("raw 4-byte any at 1000, 1000 lines", 593457617),
  ("raw 4-byte canonical at 1000, 1000 lines", 611205454),
  ("depth at limit any at 1000, 1000 lines", 329420769),
  ("depth at limit canonical at 1000, 1000 lines", 329799660),
  ("whitespace any at 1000, 1000 lines", 201201186),
  ("short numbers any at 1000, 1000 lines", 1599247833),
  ("short numbers canonical at 1000, 1000 lines", 3271327027),
  ("shared prefix sorted any at 10, 10 lines", 24334),
  ("shared prefix sorted canonical at 10, 10 lines", 24204),
  ("shared prefix reversed any at 10, 10 lines", 24334),
  ("shared prefix reversed canonical at 10, 10 lines", 24204),
  ("tiny tables any at 10, 10 lines", 84249),
  ("tiny tables canonical at 10, 10 lines", 98790),
  ("escapes any at 10, 10 lines", 27516),
  ("escapes canonical at 10, 10 lines", 27615),
  ("surrogate escapes any at 10, 10 lines", 27516),
  ("raw 4-byte any at 10, 10 lines", 75669),
  ("raw 4-byte canonical at 10, 10 lines", 77140),
  ("depth at limit any at 10, 10 lines", 56240),
  ("depth at limit canonical at 10, 10 lines", 72200),
  ("whitespace any at 10, 10 lines", 40221),
  ("short numbers any at 10, 10 lines", 24194),
  ("short numbers canonical at 10, 10 lines", 24134),
  ("shared prefix sorted any at 0, 1 lines", 2740),
  ("shared prefix sorted canonical at 0, 1 lines", 2727),
  ("shared prefix reversed any at 0, 1 lines", 2740),
  ("shared prefix reversed canonical at 0, 1 lines", 2727),
  ("tiny tables any at 0, 1 lines", 2726),
  ("tiny tables canonical at 0, 1 lines", 2720),
  ("escapes any at 0, 1 lines", 3059),
  ("escapes canonical at 0, 1 lines", 3056),
  ("surrogate escapes any at 0, 1 lines", 3059),
  ("raw 4-byte any at 0, 1 lines", 3059),
  ("raw 4-byte canonical at 0, 1 lines", 3056),
  ("depth at limit any at 0, 1 lines", 2870),
  ("depth at limit canonical at 0, 1 lines", 4476),
  ("whitespace any at 0, 1 lines", 4321),
  ("short numbers any at 0, 1 lines", 2726),
  ("short numbers canonical at 0, 1 lines", 2720)]

def againstBaseline (what name : String) (baseline : List (String × Nat)) (count : Nat) : IO Unit := do
  match baseline.lookup name with
  | none => throw (IO.userError s!"{what} {name}: no baseline count")
  | some base =>
    IO.println s!"{what} {name}: {count} instructions, {count * 1000 / base}‰ of its baseline {base}"
    unless count ≤ base * 105 / 100 + 20000 do
      throw (IO.userError s!"{what} {name}: {count} instructions, more than 5% and 20000 over its baseline {base}")

@[tests] def readInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    againstBaseline "read" name readBaseline (Native.readInstructions sp maxDepth text.toUTF8)

@[tests] def renderInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in countInputs do
    if let .ok v := Value.read sp maxDepth text.toUTF8 then
      againstBaseline "render" name renderBaseline (Native.renderInstructions v)

@[tests] def streamInstructionsBaseline : IO Unit := do
  for (name, sp, maxDepth, text) in streamInputs do
    againstBaseline "stream" name streamBaseline (Native.streamInstructions sp maxDepth text.toUTF8)
