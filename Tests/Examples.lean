module

import ExactJSON
meta import ExactJSON

open ExactJSON

def ff (x : Float) : FiniteFloat := (FiniteFloat.ofFloat? x).get!

def readText (s : String) : Except String Value := ((Value.reader 10000).run s.toUTF8).mapError ReadError.text

def offsetOf (s : String) : Option Nat :=
  match (Value.reader 10000).run s.toUTF8 with
  | .ok _ => none
  | .error e => some e.offset

def decodeText {α : Type} [ToValue α] [FromValue α] (s : String) : Except String α :=
  ((Value.reader 10000).decode.run s.toUTF8).mapError DecodeError.text

/-- What each part of a framed text reads as: its canonical text, or why it has none. -/
def shownParts (rs : Array (Except (FrameError ReadError) Value)) : Array String :=
  rs.map fun
    | .ok v => v.render
    | .error e => e.text ReadError.text

def linesText (s : String) : Array String := shownParts ((Value.reader 10000).lines.run s.toUTF8)

def seqText (s : String) : Array String := shownParts ((Value.reader 10000).seq.run s.toUTF8)

/-- The canonical text of JSON Lines: each line's canonical text and a line feed, if every line has a value. The
lines are canonical when it is their text. -/
def linesCanonical (s : String) : Option String :=
  String.join <$> ((Value.reader 10000).lines.run s.toUTF8).toList.mapM (·.toOption.map (·.render ++ "\n"))

/-- The canonical text of a JSON text sequence: each element's canonical text after a record separator and before a
line feed, if every element has a value. The elements are canonical when it is their text. -/
def seqCanonical (s : String) : Option String :=
  String.join <$> ((Value.reader 10000).seq.run s.toUTF8).toList.mapM (·.toOption.map ("\x1e" ++ ·.render ++ "\n"))

/-- Whether `s` is the canonical text of its value: what its value is written as, compared with it. -/
def check (s : String) : String :=
  match readText s with
  | .ok v => if v.render == s then "ok" else s!"read, but written back as {v.render}"
  | .error e => e

/-- Whether `s` is a JSON text other than the canonical text of its value, which is `canonical`. -/
def spelled (s canonical : String) : Bool :=
  match readText s with
  | .ok v => v.render != s && v.render == canonical
  | .error _ => false

def notJson (s : String) : Bool := !(readText s).isOk

def gives {ε α : Type} [BEq α] (e : Except ε α) (x : α) : Bool :=
  match e with
  | .ok y => y == x
  | .error _ => false

def errorOf {α : Type} (e : Except String α) : String :=
  match e with
  | .ok _ => "ok"
  | .error e => e

#guard ["null", "true", "false", "0", "-17", "123456789012345678901234567890", "1.0", "0.0", "0.1",
  "15e-8", "1e16", "5e-324", "17976931348623157e292", "\"\"", "\"a\\tb\"", "[]", "{}",
  "[1,2.5,\"x\",null,[],{}]", "{\"a\":{\"b\":[null]},\"b\":1}"].all (check · == "ok")
#guard spelled "100000.0" "1e5"
#guard spelled "1.50" "1.5"
#guard spelled "1.0e+16" "1e16"
#guard spelled "0.00001" "1e-5"
#guard spelled "12.5e1" "125.0"
#guard spelled "37.7749e0" "37.7749"
#guard spelled "0.0625" "625e-4"
#guard ["0.1000000000000000055511151231257827", "9007199254740993.0", "1e400", "-1e-400",
  "12345678901234567890123456789e-5028"].all (check · == "ok")
#guard spelled "-0" "0"
#guard spelled "-0.0" "0.0"
#guard notJson "01"
#guard notJson "-01"
#guard notJson "00.5"
#guard spelled "1.0e400" "1e400"
#guard spelled ("1e" ++ String.ofList (List.replicate 5000 '0') ++ "1") "1e1"
#guard spelled ("1.0e" ++ String.ofList (List.replicate 2000 '9')) ("1e" ++ String.ofList (List.replicate 2000 '9'))
#guard spelled ("1.0e-" ++ String.ofList (List.replicate 2000 '9')) ("1e-" ++ String.ofList (List.replicate 2000 '9'))
#guard spelled ("0.0e" ++ String.ofList (List.replicate 100000 '9')) "0.0"
#guard check " 1" == "read, but written back as 1"
#guard spelled "[1, 2]" "[1,2]"
#guard spelled "{\"a\": 1}" "{\"a\":1}"
#guard spelled "1\n" "1"

#guard Value.render (.string "tab\t nl\n cr\r bs\x08 ff\x0c q\" bsl\\ nul\x00 us\x1f") ==
  "\"tab\\t nl\\n cr\\r bs\\b ff\\f q\\\" bsl\\\\ nul\\u0000 us\\u001f\""
#guard Value.render (.string "\x7f\u0085\u009b\u2028\u2029/é😀\u200d\ufe0f") ==
  "\"\\u007f\\u0085\\u009b\\u2028\\u2029/é😀\u200d\ufe0f\""
#guard check "\"\\u007f\\u0085\\u2028\\u2029\"" == "ok"
#guard spelled "\"\x7f\"" "\"\\u007f\""
#guard spelled "\"a\u0085\"" "\"a\\u0085\""
#guard spelled "\"\u2028\"" "\"\\u2028\""
#guard spelled "\"\\u009B\"" "\"\\u009b\""
#guard spelled "\"\\/\"" "\"/\""
#guard spelled "\"\\u0041\"" "\"A\""
#guard spelled "\"\\u0100\"" "\"Ā\""
#guard spelled "\"\\u000a\"" "\"\\n\""
#guard spelled "\"\\u0022\"" "\"\\\"\""
#guard spelled "\"\\u001F\"" "\"\\u001f\""
#guard spelled "\"\\ud83d\\ude00\"" "\"😀\""
#guard notJson "\"\\udc00\""
#guard notJson "\"a\tb\""

#guard check ("{\"B\":1,\"a\":2,\"" ++ String.singleton (Char.ofNat 0xFFFF) ++ "\":3,\"" ++
  String.singleton (Char.ofNat 0x10000) ++ "\":4}") == "ok"
#guard spelled "{\"b\":1,\"a\":2}" "{\"a\":2,\"b\":1}"
#guard check "{\"a\":1,\"a\":2}" == "at byte 9: the table already has this name"
#guard check "{\"a\":null}" == "ok"
#guard (Value.tableOf [("b", .array #[.tableOf [("d", .null), ("c", .integer 1)]]), ("a", .null)]).render ==
  "{\"a\":null,\"b\":[{\"c\":1,\"d\":null}]}"
#guard Rfc8259.read? (Value.tableOf [("b", .array #[.tableOf [("d", .null), ("c", .integer 1)]]), ("a", .null)]).render ==
  some (.tableOf [("a", .null), ("b", .array #[.tableOf [("c", .integer 1), ("d", .null)]])])
#guard Value.tableOf [("k", .null), ("j", .null), ("k", .integer 2)] == .tableOf [("j", .null), ("k", .null)]

#guard ["", "{", "[1,]", "[,1]", "{\"a\":1,}", "1.", ".5", "-", "1e", "+1", "tru", "nul",
  "[1 2]", "{}x", "'a'", "{1:2}", "NaN", "Infinity", "\"\\x\"", "0x10", "1_000"].all notJson

#guard (Value.tableOf [("b", .integer 1), ("a", .integer 2)]).render == "{\"a\":2,\"b\":1}"
#guard (Value.decimal (Decimal.normalize 150 (-2))).render == "1.5"
#guard (Value.decimal (Decimal.normalize 10 0)).render == "1e1"
#guard Decimal.normalize 10 0 == ⟨1, 1, by decide⟩
#guard Decimal.normalize (-150) 3 == ⟨-15, 4, by decide⟩
#guard Decimal.normalize 0 7 == ⟨0, 0, by decide⟩
#guard gives (decodeText "1.5" : Except String Decimal) ⟨15, -1, by decide⟩
#guard gives (decodeText "0.1000000000000000055511151231257827" : Except String Decimal)
  ⟨1000000000000000055511151231257827, -34, by decide⟩
#guard (toValue (⟨1000000000000000055511151231257827, -34, by decide⟩ : Decimal)).render ==
  "0.1000000000000000055511151231257827"
#guard errorOf (decodeText "1" : Except String Decimal) == "expected a decimal, found integer 1"
#guard gives (decodeText "1.50" : Except String Decimal) ⟨15, -1, by decide⟩
#guard check "0.1000000000000000055511151231257827" == "ok"
#guard gives (readText "0.1000000000000000055511151231257827")
  (.decimal ⟨1000000000000000055511151231257827, -34, by decide⟩)
#guard gives (readText "-0.0") (.decimal ⟨0, 0, by decide⟩)
#guard check "1e400" == "ok"
#guard gives (readText "1e400") (.decimal ⟨1, 400, by decide⟩)
#guard gives ((decodeText "0.1" : Except String FiniteFloat).map (·.val.toBits)) (0.1 : Float).toBits
#guard errorOf (decodeText "0.1000000000000000055511151231257827" : Except String FiniteFloat) ==
  "expected the shortest decimal of a float: write 0.1, not 0.1000000000000000055511151231257827"
#guard errorOf (decodeText "9007199254740993.0" : Except String FiniteFloat) ==
  "expected the shortest decimal of a float: write 9007199254740992.0, not 9007199254740993.0"
#guard errorOf (decodeText "1e400" : Except String FiniteFloat) == "a float beyond the range of binary64: 1e400"
#guard errorOf (decodeText "1e-400" : Except String FiniteFloat) ==
  "expected the shortest decimal of a float: write 0.0, not 1e-400"
#guard errorOf (decodeText "-1e-400" : Except String FiniteFloat) == "a float -0.0, which is not a JSON number: -1e-400"
#guard ["0.0", "-0.0", "-0e5"].all fun s =>
  gives ((decodeText s : Except String FiniteFloat).map (·.val.toBits)) (0.0 : Float).toBits
#guard gives ((fromValue? (.tableOf [("b", .integer 1), ("a", .integer 2)]) : Except String (Std.ExtTreeMap String Nat)).map
  (·.toList)) [("a", 2), ("b", 1)]
#guard toValue (Std.ExtTreeMap.ofList [("b", 1), ("a", 2)] compare : Std.ExtTreeMap String Nat) ==
  .tableOf [("a", .integer 2), ("b", .integer 1)]

#guard check "[[[[" == "at byte 4: the text ends early"
#guard check "{\"a\":[{\"b\":" == "at byte 11: the text ends early"
#guard check (String.ofList (List.replicate 2000 '[' ++ List.replicate 2000 ']')) == "ok"
#guard check (String.ofList (List.replicate 2000 '[')) ==
  "at byte 2000: the text ends early"

def canon (s : String) : String :=
  match readText s with
  | .ok v => v.render
  | .error e => e

#guard canon " {\"b\" : [1, 2.50, -0, 1E+2, 1e-2, 0.5e1], \"a\":\t\"\\u00e9\\/\\ud83d\\ude00\\n\"}\r\n" ==
  "{\"a\":\"é/😀\\n\",\"b\":[1,2.5,0,1e2,1e-2,5.0]}"
#guard ["-0.0", "-0e5", "0.000", "-0.00e-7", "0E0"].all (canon · == "0.0")
#guard canon "-0" == "0"
#guard canon "[ ]" == "[]"
#guard canon "{ }" == "{}"
#guard ["null", "true", "-17", "1e16", "[1,2.5,\"x\",{}]", "{\"a\":{\"b\":[null]},\"b\":1}"].all
  fun s => canon s == s
#guard ["", " ", "[1,]", "{\"a\":1,}", "01", "-01", "-", "1.", ".5", "+1", "1e", "NaN", "Infinity", "'a'",
  "[1 2]", "{\"a\" 1}", "{a:1}", "\"\t\"", "\"\\x\"", "\"\\u12\"", "// c\n1", "\ufeff1", "tru", "1 2",
  "[", "{\"a\":1", "\"a", "0x10"].all fun s => !(readText s).isOk
#guard canon "{\"a\":1,\"a\":2}" == "at byte 9: the table already has this name"
#guard canon "\"\\udc00\"" == "at byte 4: the string holds an unpaired surrogate"
#guard canon "\"\\ud800x\"" == "at byte 7: the string holds an unpaired surrogate"
#guard canon "1.0e400" == "1e400"
#guard canon "[\"\uFFFF\",\"\\ufdd0\"]" == "[\"\uFFFF\",\"\uFDD0\"]"
#guard canon "[1,]" == "at byte 3: no JSON text goes on with this byte"

#guard linesText "{\"a\":1}\n[2]\n" == #["{\"a\":1}", "[2]"]
#guard linesText "" == #[]
#guard linesText "{\"a\":1}\n[2]" == #["{\"a\":1}", "no line feed at its end"]
#guard linesText "1\n[\n3" == #["1", "at byte 1: the text ends early", "no line feed at its end"]
#guard linesText "1\n[2]\n3" == #["1", "[2]", "no line feed at its end"]
#guard linesText "1\n[\n3\n" == #["1", "at byte 1: the text ends early", "3"]
#guard linesText "1\n\n2\n" == #["1", "at byte 0: the text ends early", "2"]
#guard linesText "1\r\n" == #["1"]
#guard linesCanonical "{\"a\":1}\n[2]\n" == some "{\"a\":1}\n[2]\n"
#guard linesCanonical "1\r\n" == some "1\n"
#guard linesCanonical "{\"a\": 1}\n2\n" == some "{\"a\":1}\n2\n"
#guard linesCanonical "1\n[\n3\n" == none

#guard seqText "\x1e{\"a\":2,\"b\":1}\n\x1e[2]\n" == #["{\"a\":2,\"b\":1}", "[2]"]
#guard seqText "" == #[]
#guard seqText "\x1e" == #["no line feed at its end"]
#guard seqText "\x1e\x1e1\n\x1e" == #["no line feed at its end", "1", "no line feed at its end"]
#guard seqText "\x1e{\"b\":1,\"a\":2}\n" == #["{\"a\":2,\"b\":1}"]
#guard seqText "\x1e[1,\n2]\n" == #["[1,2]"]
#guard seqCanonical "\x1e{\"a\":2,\"b\":1}\n\x1e[2]\n" == some "\x1e{\"a\":2,\"b\":1}\n\x1e[2]\n"
#guard seqCanonical "\x1e{\"b\":1,\"a\":2}\n\x1e[1,\n2]\n" == some "\x1e{\"a\":2,\"b\":1}\n\x1e[1,2]\n"
#guard seqCanonical "\x1e1\n\x1e2" == none
#guard seqText "1\n\x1e2\n" == #["bytes come before the first record separator", "2"]
#guard seqText "\x1e1\n\x1e2" == #["1", "no line feed at its end"]
#guard seqText "\x1e1 \n" == #["1"]
#guard seqText "\x1e1\n\n" == #["1"]
#guard seqCanonical "\x1e1 \n\x1e1\n\n" == some "\x1e1\n\x1e1\n"
#guard seqText "\x1e1\n2\n" == #["at byte 2: no JSON text goes on with this byte"]
-- A part whose bytes end inside a character, at the line feed after them.
#guard shownParts ((Value.reader 10000).lines.run ⟨#[0x31, 0x0A, 0x22, 0xC3, 0x0A]⟩) ==
  #["1", "at byte 2: not UTF-8: the text ends inside a character"]
#guard shownParts ((Value.reader 10000).seq.run ⟨#[0x1E, 0x31, 0x0A, 0x1E, 0x22, 0xC3, 0x0A]⟩) ==
  #["1", "at byte 2: not UTF-8: the text ends inside a character"]

structure Run where
  name : String
  iters : Nat
  time? : Option FiniteFloat
  day : LocalDate

derive_json ToValue, FromValue for Run

def run : Run := { name := "a", iters := 3, time? := some (ff 2.0), day := { year := 2024, month := 2, day := 29 } }

#guard (toValue run).render == "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\",\"time\":2.0}"
#guard (toValue { run with time? := none }).render == "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\"}"
#guard gives ((decodeText ((toValue run).render) : Except String Run).map (fun a => (toValue a).render)) ((toValue run).render)
#guard gives ((decodeText ((toValue { run with time? := none }).render) : Except String Run).map (fun a => (toValue a).render))
  ((toValue { run with time? := none }).render)
#guard errorOf (decodeText "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\",\"time\":2}" : Except String Run) ==
  "time: expected a float, found integer 2"
#guard gives ((decodeText "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\",\"x\":0}" : Except String Run).map (fun a => (toValue a).render))
  "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\"}"
#guard errorOf (decodeText "{\"day\":\"2024-02-29\",\"iters\":3,\"name\":\"a\",\"time\":null}" : Except String Run) ==
  "time: expected a float, found null"
#guard errorOf (decodeText "{\"day\":\"2024-02-29\",\"name\":\"a\"}" : Except String Run) == "missing key \"iters\""
#guard errorOf (decodeText "{\"day\":\"2023-02-29\",\"iters\":1,\"name\":\"a\"}" : Except String Run) ==
  "day: expected a date-time, date or time in canonical RFC 3339 form, found string \"2023-02-29\""

#guard (toValue #[some 1, none, some 3]).render == "[1,null,3]"
#guard gives (decodeText "[1,null,3]" : Except String (Array (Option Nat))) #[some 1, none, some 3]

structure Twice where
  x : Option (Option Nat)

derive_json ToValue, FromValue for Twice

#guard [({ x := none } : Twice), { x := some none }, { x := some (some 2) }].map (fun a => (toValue a).render) ==
  ["{}", "{\"x\":null}", "{\"x\":2}"]
#guard ["{}", "{\"x\":null}", "{\"x\":2}"].all fun s =>
  gives ((decodeText s : Except String Twice).map (fun a => (toValue a).render)) s

structure Box (α : Type) where
  x : α

derive_json ToValue, FromValue for Box

inductive Leaf (α : Type) where
  | leaf (x : α)

derive_json ToValue, FromValue for Leaf

#guard (toValue ({ x := none } : Box (Option Nat))).render == "{\"x\":null}"
#guard (toValue ({ x := some 1 } : Box (Option Nat))).render == "{\"x\":1}"
#guard (decodeText "{\"x\":null}" : Except String (Box (Option Nat))).isOk
#guard !(decodeText "{}" : Except String (Box (Option Nat))).isOk
#guard (toValue (Leaf.leaf (none : Option Nat))).render == "{\"leaf\":{\"x\":null}}"
#guard (toValue ({ x := 3 } : Box Nat)).render == "{\"x\":3}"

inductive Shape where
  | circle (radius : FiniteFloat)
  | rect (w h : FiniteFloat)
  | pair (n : Nat) (s : String)
  | dot

derive_json ToValue, FromValue for Shape

#guard [Shape.circle (ff 1), .rect (ff 2) (ff 0.5), .pair 7 "s", .dot].map (fun a => (toValue a).render) ==
  ["{\"circle\":{\"radius\":1.0}}", "{\"rect\":{\"h\":0.5,\"w\":2.0}}", "{\"pair\":{\"n\":7,\"s\":\"s\"}}",
    "{\"dot\":{}}"]
#guard gives ((decodeText "{\"dot\":{\"x\":1}}" : Except String Shape).map (fun a => (toValue a).render)) "{\"dot\":{}}"
#guard errorOf (decodeText "\"dot\"" : Except String Shape) ==
  "expected a table of one key, a constructor's name, found string \"dot\""
#guard errorOf (decodeText "{\"rect\":{\"w\":1.0}}" : Except String Shape) == "rect: missing key \"h\""
#guard gives ((decodeText "{\"circle\":{\"r\":1.0,\"radius\":1.0}}" : Except String Shape).map (fun a => (toValue a).render))
  "{\"circle\":{\"radius\":1.0}}"
#guard errorOf (decodeText "{\"square\":{}}" : Except String Shape) == "unknown constructor \"square\""

inductive Cmd where
  | run (verbose? : Option Bool) (level? : Option Nat)
  | stop

derive_json ToValue, FromValue for Cmd

#guard ["{\"run\":5}", "{\"run\":\"x\"}", "{\"run\":[true]}"].all fun s => !(decodeText s : Except String Cmd).isOk
#guard (decodeText "{\"run\":{}}" : Except String Cmd).isOk

#guard [0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0, -0.0].all fun x => (FiniteFloat.ofFloat? x).isNone
#guard [0.0, -5e-324, 5e-324, 1.7976931348623157e308].all fun x => (FiniteFloat.ofFloat? x).isSome
#guard (FiniteFloat.ofFloat? (-0.0 + 0.0)).map (·.val.toBits) == some (0.0 : Float).toBits
#guard (toValue #[ff 0.0, ff (-5e-324), ff 2.2250738585072014e-308, ff 1.7976931348623157e308]).render ==
  "[0.0,-5e-324,22250738585072014e-324,17976931348623157e292]"
#guard gives ((decodeText "[0.0,-5e-324,22250738585072014e-324,17976931348623157e292]" :
    Except String (Array FiniteFloat)).map fun xs => xs.map (·.val.toBits))
  #[(0.0 : Float).toBits, (-5e-324 : Float).toBits, (2.2250738585072014e-308 : Float).toBits,
    (1.7976931348623157e308 : Float).toBits]
#guard errorOf (decodeText "\"NaN\"" : Except String FiniteFloat) == "expected a float, found string \"NaN\""
#guard !(decodeText "\"Infinity\"" : Except String FiniteFloat).isOk
#guard !(decodeText "\"-Infinity\"" : Except String FiniteFloat).isOk
#guard (toValue (none : Option FiniteFloat)).render == "null"
#guard (toValue #[some (ff 1.5), none]).render == "[1.5,null]"
#guard !(decodeText "256" : Except String UInt8).isOk
#guard gives ((decodeText "-128" : Except String Int8).map (·.toInt)) (-128)

#guard ["1979-05-27T07:32:00Z", "1979-05-27T00:32:00.999999-07:00", "1979-05-27T07:32:00.5",
  "1979-05-27", "07:32:00", "23:59:60", "00:00:00.000000001"].all fun s =>
  (DateTime.parse? s).map DateTime.text == some s
#guard ["1979-05-27t07:32:00Z", "1979-05-27 07:32:00Z", "1979-05-27T07:32:00z",
  "1979-05-27T07:32:00+00:00", "1979-05-27T07:32", "07:32:00.50", "07:32:00.5000000001",
  "2024-13-01", "2023-02-29", "24:00:00", "1979-05-27T07:32:00+24:00", "1979-5-27"].all
  fun s => (DateTime.parse? s).isNone

-- The grammar of dates and times reads the text of a date or time of each kind as it, and leaves nothing.
#guard
  let may27 : LocalDate := { year := 1979, month := 5, day := 27 }
  let leapDay : LocalDate := { year := 2024, month := 2, day := 29 }
  let morning : LocalTime := { hour := 7, minute := 32, second := 0 }
  let fraction : LocalTime := { hour := 0, minute := 32, second := 0, nanosecond := 999999000 }
  let leapSecond : LocalTime := { hour := 23, minute := 59, second := 60, nanosecond := 1 }
  [DateTime.offsetDateTime { date := may27, time := morning },
    .offsetDateTime { date := may27, time := fraction, offsetMinutes := -420 },
    .offsetDateTime { date := leapDay, time := leapSecond, offsetMinutes := 1439 },
    .localDateTime { date := may27, time := morning },
    .localDateTime { date := { year := 0, month := 1, day := 1 }, time := leapSecond },
    .localDate may27, .localDate leapDay, .localDate { year := 9999, month := 12, day := 31 },
    .localTime morning, .localTime fraction, .localTime leapSecond].all
    fun d => DateTime.read? d.text.toList == some (d, [])

structure Bench where
  name : String
  iters : Nat
  time? : Option FiniteFloat
  day : LocalDate
  deriving Repr

derive_json ToValue, FromValue for Bench

/-- info: {"day":"2024-02-29","iters":100,"name":"fast","time":2.0} -/
#guard_msgs in
#eval IO.println ((toValue ({ name := "fast", iters := 100, time? := some (ff 2.0), day := { year := 2024, month := 2, day := 29 } } : Bench)).render)

/-- info: Except.error "missing key \"day\"" -/
#guard_msgs in
#eval (decodeText "{\"iters\":100,\"name\":\"fast\"}" : Except String Bench)
#guard (decodeText "{\"day\":\"2024-02-29\",\"iters\":100,\"name\":\"fast\"}" : Except String Bench).isOk
#guard errorOf (decodeText "{\"iters\":100,\"name\":\"fast\"}" : Except String Bench) == "missing key \"day\""

#guard errorOf (((Value.reader 1).run "[[1]]".toUTF8).mapError ReadError.text) ==
  "at byte 1: values nested deeper than 1 are refused"
#guard gives ((Value.reader 2).run "[[1]]".toUTF8) (.array #[.array #[.integer 1]])
#guard gives ((Value.reader 0).run "1".toUTF8) (.integer 1)
#guard offsetOf (String.ofList (List.replicate 100000 '[')) == some 10000
#guard (((Value.reader 100).run (String.ofList (List.replicate 100000 '[')).toUTF8).mapError (·.offset)) matches
  .error 100
#guard ((Value.reader 100).run ("\"" ++ String.ofList (List.replicate 1000 '[') ++ "\"").toUTF8).isOk
#guard errorOf (((Value.reader 10).run ⟨#[0x22, 0xFF, 0x22]⟩).mapError ReadError.text) ==
  "at byte 1: not UTF-8: no character begins with this byte"
#guard gives ((Value.reader 10).run " [ 1 , 2.50 ] ".toUTF8) (.array #[.integer 1, .decimal ⟨25, -1, by decide⟩])
#guard ((Value.reader 10).run " [ 1 , 2.50 ] ".toUTF8).toOption.map Value.render == some "[1,2.5]"
#guard gives ((Value.reader 10).feed (Value.reader 10).start "[1,".toUTF8 >>=
  ((Value.reader 10).feed · "2]".toUTF8) >>= (Value.reader 10).finish) (.array #[.integer 1, .integer 2])
#guard gives ("[1,".toUTF8.foldlM (Value.reader 10).step (Value.reader 10).start >>=
  ("2]".toUTF8.foldlM (Value.reader 10).step ·) >>= (Value.reader 10).finish) (.array #[.integer 1, .integer 2])
#guard ((Value.reader 10).feed (Value.reader 10).start "[1,]".toUTF8).toOption.isNone
#guard ("[1,]".toUTF8.foldlM (Value.reader 10).step (Value.reader 10).start).toOption.isNone
#guard [("[1, 2, x]", 7), ("{\"a\": 1", 7), ("01", 1), ("1.]", 2), ("nul", 3), ("nux", 2), ("\"\\u12g4\"", 5),
  ("[1] x", 4), ("[é]", 1), ("\"é", 3), ("\"\\ud800\\u0041\"", 9), ("{\"a\":1,\"a\"", 9), ("{\"a\":1,\"a", 9)].all
  fun (s, k) => offsetOf s == some k
#guard offsetOf " [ 1 ] " == none
#guard shownParts ((Value.reader 10).lines.run " 1 \r\n{ }\n".toUTF8) == #["1", "{}"]
#guard linesCanonical " 1 \r\n{ }\n" == some "1\n{}\n"

/-- Where and why the reader of values nested at most `d` deep refuses the bytes; "ok" when it reads them. -/
def refusedWithin (d : Nat) (b : ByteArray) : String := errorOf (((Value.reader d).run b).mapError ReadError.text)

-- Why reading stops, each reason of `Refusal`: the bytes end, as UTF-8, before a JSON text does, or inside a
-- character; a byte begins no character, or does not go on with the one before it; no JSON text goes on with a
-- byte, or none of a value within the bound; a name repeats in its table; a surrogate goes unpaired.
#guard refusedWithin 10 "[1, ".toUTF8 == "at byte 4: the text ends early"
#guard refusedWithin 10 ⟨#[0x22, 0xC3]⟩ == "at byte 2: not UTF-8: the text ends inside a character"
#guard refusedWithin 10 ⟨#[0x22, 0xE2, 0x82]⟩ == "at byte 3: not UTF-8: the text ends inside a character"
#guard refusedWithin 10 ⟨#[0xFF]⟩ == "at byte 0: not UTF-8: no character begins with this byte"
#guard refusedWithin 10 ⟨#[0x22, 0x80, 0x22]⟩ == "at byte 1: not UTF-8: no character begins with this byte"
#guard refusedWithin 10 ⟨#[0x22, 0xC3, 0x22]⟩ ==
  "at byte 2: not UTF-8: this byte does not go on with the character before it"
#guard refusedWithin 10 ⟨#[0x22, 0xE2, 0x82, 0x22]⟩ ==
  "at byte 3: not UTF-8: this byte does not go on with the character before it"
-- 0xED 0xA0 would begin the bytes of a surrogate, which are not UTF-8.
#guard refusedWithin 10 ⟨#[0x22, 0xED, 0xA0, 0x80, 0x22]⟩ ==
  "at byte 2: not UTF-8: this byte does not go on with the character before it"
-- No character begins with 0xC0 or 0xC1, which would begin overlong bytes, or with a byte from 0xF5 on, which would
-- begin bytes past U+10FFFF; nor goes on with a second byte that would make them so.
#guard refusedWithin 10 ⟨#[0x22, 0xC0]⟩ == "at byte 1: not UTF-8: no character begins with this byte"
#guard refusedWithin 10 ⟨#[0x22, 0xC1]⟩ == "at byte 1: not UTF-8: no character begins with this byte"
#guard refusedWithin 10 ⟨#[0x22, 0xF5]⟩ == "at byte 1: not UTF-8: no character begins with this byte"
#guard refusedWithin 10 ⟨#[0x22, 0xE0, 0x80]⟩ ==
  "at byte 2: not UTF-8: this byte does not go on with the character before it"
#guard refusedWithin 10 ⟨#[0x22, 0xF0, 0x80]⟩ ==
  "at byte 2: not UTF-8: this byte does not go on with the character before it"
#guard refusedWithin 10 ⟨#[0x22, 0xF4, 0x90]⟩ ==
  "at byte 2: not UTF-8: this byte does not go on with the character before it"
#guard refusedWithin 10 ⟨#[0x22, 0xF0, 0x90, 0x80, 0x22]⟩ ==
  "at byte 4: not UTF-8: this byte does not go on with the character before it"
#guard refusedWithin 10 "[1,]".toUTF8 == "at byte 3: no JSON text goes on with this byte"
#guard refusedWithin 10 "1 2".toUTF8 == "at byte 2: no JSON text goes on with this byte"
-- A character past ASCII outside a string, which its first byte may begin: no JSON text goes on with any.
#guard refusedWithin 10 "[é]".toUTF8 == "at byte 1: no JSON text goes on with this byte"
#guard refusedWithin 10 ⟨#[0xC3]⟩ == "at byte 0: no JSON text goes on with this byte"
-- A control character, or an escape that RFC 8259 has not, refused by the grammar after a high surrogate too.
#guard refusedWithin 10 "\"\\ud800\t\"".toUTF8 == "at byte 7: no JSON text goes on with this byte"
#guard refusedWithin 10 "\"\\ud800\\x\"".toUTF8 == "at byte 8: no JSON text goes on with this byte"
#guard refusedWithin 3 "[[[[1]]]]".toUTF8 == "at byte 3: values nested deeper than 3 are refused"
#guard refusedWithin 3 "[[[{\"a\":1}]]]".toUTF8 == "at byte 3: values nested deeper than 3 are refused"
#guard refusedWithin 3 "[[[1]]]".toUTF8 == "ok"
-- Within the bound 0, no array or table: the byte that opens one is refused.
#guard refusedWithin 0 "[]".toUTF8 == "at byte 0: values nested deeper than 0 are refused"
#guard refusedWithin 0 "{}".toUTF8 == "at byte 0: values nested deeper than 0 are refused"
#guard refusedWithin 0 "1".toUTF8 == "ok"
#guard refusedWithin 10 "{\"a\":1,\"a\":2}".toUTF8 == "at byte 9: the table already has this name"
#guard refusedWithin 10 "{\"a\":1,\"b\":{\"a\":2},\"b\":3}".toUTF8 == "at byte 21: the table already has this name"
#guard refusedWithin 10 "{\"é\":1,\"\\u00e9\":2}".toUTF8 == "at byte 15: the table already has this name"
-- A high surrogate before the end of its string, a character, a short escape, or a `\u` escape of no low surrogate,
-- in a string or a name; and a low surrogate after none, at its second hex digit.
#guard refusedWithin 10 "\"\\ud800\"".toUTF8 == "at byte 7: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800x\"".toUTF8 == "at byte 7: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800A\"".toUTF8 == "at byte 7: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800\\n\"".toUTF8 == "at byte 8: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800\\u0041\"".toUTF8 == "at byte 9: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800\\ud800\"".toUTF8 == "at byte 10: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\udc00\"".toUTF8 == "at byte 4: the string holds an unpaired surrogate"
#guard refusedWithin 10 "{\"\\ud800\":1}".toUTF8 == "at byte 8: the string holds an unpaired surrogate"
-- A character past ASCII after a lone high surrogate, which its first byte may begin: each leaves it unpaired.
#guard refusedWithin 10 "\"\\ud800é\"".toUTF8 == "at byte 7: the string holds an unpaired surrogate"
#guard refusedWithin 10 "\"\\ud800\\udc00\"".toUTF8 == "ok"

#guard [" 1", "1.50", "0.0000", "1.5e0", "-0", "-0.0", "[1, 2]", "{\"b\":1,\"a\":2}", "\"\\/\"", "\"\\u0041\"",
  "\"\\u00E9\"", "\"\u0080\"", "1.0e5"].all fun s => (readText s).isOk && check s != "ok"
#guard [("1.50]", 4), ("-0]", 2), ("12345678901234567.", 18), ("{\"b\":1,\"ba", 10)].all
  fun (s, k) => offsetOf s == some k
#guard check "1 " == "read, but written back as 1"
#guard check "[1, 2]" == "read, but written back as [1,2]"
#guard check "\"\\u00E9\"" == "read, but written back as \"é\""
#guard ["1.5", "1.501", "-0.5", "1e-4", "1e16", "12345678901234567", "\"\\u0080\"", "{\"a\":1,\"b\":2}"].all
  (check · == "ok")
