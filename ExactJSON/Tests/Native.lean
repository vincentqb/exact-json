module

public import ExactJSON.Native
public import ExactJSON.Read
meta import SoftwareChallenge

public section

open ExactJSON

def work (n : Nat) : Nat := (n + 1) * (Nat.log2 (n + 1) + 1) ^ 2

def keyed (i : Nat) : String := "\"k" ++ String.ofList ((toString (i + 10000000)).toList.drop 1) ++ "\":1"

def timingInputs : List (String × Spelling × Nat × String) :=
  let n := 1000000
  let ints := "[" ++ String.join (List.replicate n "1,") ++ "1]"
  let strs := "\"" ++ String.join (List.replicate (n / 4) "ab\\né\\u0001") ++ "\""
  let deep := String.ofList (List.replicate 200000 '[') ++ "1" ++ String.ofList (List.replicate 200000 ']')
  let sorted := "{" ++ ",".intercalate ((List.range 300000).map keyed) ++ "}"
  let unsorted := "{" ++ ",".intercalate ((List.range 300000).reverse.map keyed) ++ "}"
  let bigInt := String.ofList ('1' :: List.replicate n '7')
  let bigDecimal := "1." ++ String.ofList (List.replicate n '3') ++ "1"
  let decimals := "[" ++ ",".intercalate (List.replicate (n / 10) "2.25e40") ++ "]"
  let canonicalStrs := "\"" ++ String.join (List.replicate (n / 4) "ab\\né\\u0001") ++ "\""
  let early := String.ofList (List.replicate (2 * n) '[')
  let late := ints ++ "x"
  [("ints any", .any, 10, ints), ("ints canonical", .canonical, 10, ints), ("strings any", .any, 10, strs),
    ("deep any", .any, 300000, deep), ("deep canonical", .canonical, 300000, deep),
    ("sorted table any", .any, 10, sorted), ("sorted table canonical", .canonical, 10, sorted),
    ("unsorted table any", .any, 10, unsorted), ("big integer any", .any, 10, bigInt),
    ("big integer canonical", .canonical, 10, bigInt), ("big decimal any", .any, 10, bigDecimal),
    ("big decimal canonical", .canonical, 10, bigDecimal), ("decimals any", .any, 10, decimals),
    ("decimals canonical", .canonical, 10, decimals), ("strings canonical", .canonical, 10, canonicalStrs),
    ("early failure any", .any, 1000, early), ("late failure any", .any, 10, late)]

@[tests ExactJSON.Native.read_time] def readTimeWithinBound : IO Unit := do
  for (name, sp, maxDepth, text) in timingInputs do
    let b := text.toUTF8
    let t := Native.readNanos sp maxDepth b
    IO.println s!"{name}: {b.size} bytes, {t / 1000000} ms, {t * 1000 / work b.size} ps per unit"
    unless t ≤ Native.timeBound b.size do
      throw (IO.userError s!"{name}: {t} ns, over the bound of {Native.timeBound b.size} ns")
