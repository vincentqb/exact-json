module

public import ExactJSONCLI.Program
import SoftwareChallenge.Tests
meta import ExactJSONCLI.Program
meta import SoftwareChallenge

open ExactJSON ExactJSON.CLI

public section

/-- A part as `exactjson` shows it: its text, or why it has none. -/
def shownPart : Except (FrameError ReadError) String → String
  | .ok text => text
  | .error e => s!"error: {e.text ReadError.text}"

/-- What `normalizer` yields for the text `s`, each part shown. -/
def shown (s : String) : Array String := (normalizer.run s.toUTF8).map shownPart

/-- What `exactjson` is meant to write for the bytes `b`, by its statement, each part shown. -/
def meant (b : ByteArray) : Array String := (output b).map shownPart

/-- `s` nested `d` deep in arrays. -/
def nested (d : Nat) (s : String) : String :=
  String.ofList (List.replicate d '[') ++ s ++ String.ofList (List.replicate d ']')

def refusedChar (offset : Nat) : String :=
  s!"error: at byte {offset}: no JSON text within the depth limit goes on with this character"

-- No bytes: no parts.
#guard shown "" == #[]
-- A record separator first: a JSON text sequence, each element after its separator.
#guard shown "\x1e1\n\x1e[2, 3]\n" == #["\x1e1\n", "\x1e[2,3]\n"]
#guard shown "\x1e {\"b\": 1, \"a\": 2}\n" == #["\x1e{\"a\":2,\"b\":1}\n"]
-- A first line that reads as a value: JSON Lines.
#guard shown "{\"b\": 1, \"a\": 2}\n[1, 2]\n" == #["{\"a\":2,\"b\":1}\n", "[1,2]\n"]
#guard shown "1\n" == #["1\n"]
-- A pretty-printed text: its first line does not read as a value, so it is one text.
#guard shown "{\n  \"b\": [\n    1,\n    2\n  ],\n  \"a\": null\n}\n" == #["{\"a\":null,\"b\":[1,2]}\n"]
#guard shown "\n1\n" == #["1\n"]
#guard shown "\n\n" == #["error: at byte 2: the text ends early"]
-- No line feed: one text.
#guard shown "  [1, 2]  " == #["[1,2]\n"]
#guard shown "1" == #["1\n"]
#guard shown "[1.50, 2E+3, 1e2]" == #["[1.5,2e3,1e2]\n"]
-- CRLF: a carriage return is whitespace, so the first line reads, and each line reads without it.
#guard shown "1\r\n[2]\r\n" == #["1\n", "[2]\n"]
#guard shown "{\r\n  \"a\": 1\r\n}\r\n" == #["{\"a\":1}\n"]
-- Errors in JSON Lines: a line that does not read, and bytes after the last line feed.
#guard shown "1\nx\n3" == #["1\n", refusedChar 0, "error: no line feed at its end"]
#guard shown "1\n\n2\n" == #["1\n", "error: at byte 0: the text ends early", "2\n"]
#guard shown "1\n[\n]\n" == #["1\n", "error: at byte 1: the text ends early", refusedChar 0]
-- Errors in one text: where `Value.reader` refuses it, in the first line or after it.
#guard shown "{\n" == #["error: at byte 2: the text ends early"]
#guard shown "[1,]\n2\n" == #[refusedChar 3]
#guard shown "1 2\n" == #[refusedChar 2]
#guard shown "[\n1,\n]\n" == #[refusedChar 5]
#guard (normalizer.run ⟨#[0xff]⟩).map shownPart == #["error: at byte 0: not UTF-8"]
#guard (normalizer.run ⟨#[0x31, 0x0a, 0x22, 0xff, 0x22, 0x0a]⟩).map shownPart == #["1\n", "error: at byte 1: not UTF-8"]
-- Errors in a JSON text sequence: an element that does not read, and one with no line feed at its end.
#guard shown "\x1e1\n\x1ex\n\x1e2" == #["\x1e1\n", refusedChar 0, "error: no line feed at its end"]
#guard shown "\x1e" == #["error: no line feed at its end"]
#guard shown "\x1e1\n\x1e\n" == #["\x1e1\n", "error: at byte 0: the text ends early"]
-- A value 1000 deep is read, and one 1001 deep refused at its 1001st bracket, in each framing.
#guard shown (nested 1000 "") == #[nested 1000 "" ++ "\n"]
#guard shown (nested 1001 "") == #[refusedChar 1000]
#guard shown (nested 1000 "" ++ "\n" ++ nested 1000 "" ++ "\n") == #[nested 1000 "" ++ "\n", nested 1000 "" ++ "\n"]
#guard shown ("1\n" ++ nested 1001 "" ++ "\n") == #["1\n", refusedChar 1000]
#guard shown ("\x1e" ++ nested 1000 "1" ++ "\n") == #["\x1e" ++ nested 1000 "1" ++ "\n"]
#guard shown ("\x1e" ++ nested 1001 "1" ++ "\n") == #[refusedChar 1000]
-- Each of these is what the statement says `exactjson` writes.
#guard ["", "\x1e1\n\x1ex\n\x1e2", "1\nx\n3", "{\n  \"a\": 1\n}\n", "  [1, 2]  ", "1\r\n[2]\r\n", "\n1\n", "[1,]\n2\n",
    nested 1001 ""].all fun s => shown s == meant s.toUTF8

/-- What `normalizer` yields for `b` when its bytes arrive in chunks of `n`, each part shown. -/
def inChunks (n : Nat) (b : ByteArray) : Array String := Id.run do
  let mut state := normalizer.start
  let mut parts := #[]
  for i in [0:(b.size + n - 1) / n] do
    let (next, more) := normalizer.feed state (b.extract (i * n) ((i + 1) * n))
    state := next
    parts := parts ++ more.map shownPart
  return parts ++ (normalizer.finish state).toArray.map shownPart

/-- Texts of each framing, of parts that read and parts that do not, the first line long or short. -/
def samples : List String :=
  ["", "1", "1\n", "\n", "\n1\n", "1\n2\n3", "1\nx\n3\n", "{\n  \"a\": [1, 2],\n  \"b\": \"é\"\n}\n",
    "{\"a\": [1, 2]}\r\n{\"b\": \"\\u00e9\"}\r\n", "\x1e1\n\x1e{\"a\": 2}\n\x1ex\n\x1e", "\x1e", "[1,]\n2\n",
    "[" ++ ",".intercalate (List.replicate 3000 "1") ++ "]\n" ++ nested 50 "" ++ "\n",
    "\"" ++ String.ofList (List.replicate 70000 'a') ++ "\"", nested 1000 "" ++ "\n" ++ nested 1001 "" ++ "\n"]

/-- The native code of `normalizer` yields the same however the bytes arrive, as `feed_eq` proves of the model, and
what `output` says. -/
@[tests] def anyChunks : IO Unit := do
  for s in samples do
    let b := s.toUTF8
    let whole := shown s
    unless whole == meant b do throw (IO.userError s!"{s.take 40}: {whole} is not what the statement says")
    for n in [1, 2, 3, 7, 64, 4096, 65536] do
      unless inChunks n b == whole do
        throw (IO.userError s!"{s.take 40}: in chunks of {n} bytes, the parts are {inChunks n b}, not {whole}")

/-- What `exactjson` writes on standard output and standard error for the bytes `b` and the arguments `args`, and
the code it returns. -/
def run (args : List String) (b : ByteArray) : IO (String × String × UInt32) := do
  let input ← IO.mkRef { data := b : IO.FS.Stream.Buffer }
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let code ← program args (.ofBuffer input) (.ofBuffer out) (.ofBuffer err)
  return (String.fromUTF8! (← out.get).data, String.fromUTF8! (← err.get).data, code)

def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- `exactjson` numbers the parts that have no value, by their place among all parts, and returns 1 when there is
one; it returns 0 when every part has a value, an empty input among them; with an argument, it writes its usage. -/
@[tests] def partsNumbered : IO Unit := do
  let (out, err, code) ← run [] "1\nx\n3\n[\n4".toUTF8
  expect (out == "1\n3\n") s!"lines: written {out}"
  expect (err == s!"exactjson: part 2: at byte 0: no JSON text within the depth limit goes on with this character\n\
    exactjson: part 4: at byte 1: the text ends early\nexactjson: part 5: no line feed at its end\n")
    s!"lines: reported {err}"
  expect (code == 1) s!"lines: returned {code}"
  let (out, err, code) ← run [] "\x1e1\n\x1e2\n\x1ex\n".toUTF8
  expect (out == "\x1e1\n\x1e2\n" && err == s!"exactjson: part 3: {(refusedChar 0).drop 7}\n" && code == 1)
    s!"seq: written {out}, reported {err}, returned {code}"
  let (out, err, code) ← run [] "{\n  \"a\": [1,\n}\n".toUTF8
  expect (out == "" && err == s!"exactjson: part 1: {(refusedChar 13).drop 7}\n" && code == 1)
    s!"text: written {out}, reported {err}, returned {code}"
  let (out, err, code) ← run [] "{\n  \"b\": 1,\n  \"a\": 2\n}\n".toUTF8
  expect (out == "{\"a\":2,\"b\":1}\n" && err == "" && code == 0) s!"text: written {out}, reported {err}, returned {code}"
  let (out, err, code) ← run [] ByteArray.empty
  expect (out == "" && err == "" && code == 0) s!"empty: written {out}, reported {err}, returned {code}"
  let (out, err, code) ← run ["--depth", "5"] "1\n".toUTF8
  expect (out == "" && err == usage && code == 2) s!"an argument: written {out}, reported {err}, returned {code}"

/-- Inputs of more than one read of 64 KiB: many lines, a long first line, one text across reads, and a sequence. -/
@[tests] def largeInputs : IO Unit := do
  let line := "{\"b\": [1, 2.50, \"x\"], \"a\": null}\n"
  let (out, err, code) ← run [] (String.join (List.replicate 30000 line)).toUTF8
  expect (out == String.join (List.replicate 30000 "{\"a\":null,\"b\":[1,2.5,\"x\"]}\n") && err == "" && code == 0)
    "30000 lines are not each written canonically"
  let long := "[" ++ ",".intercalate (List.replicate 100000 "1") ++ "]"
  let (out, err, code) ← run [] (long ++ "\n2\n").toUTF8
  expect (out == long ++ "\n2\n" && err == "" && code == 0) "a first line of 200 kB is not read as a line"
  let pretty := "[\n" ++ ",\n".intercalate (List.replicate 50000 "  1") ++ "\n]\n"
  let (out, err, code) ← run [] pretty.toUTF8
  expect (out == "[" ++ ",".intercalate (List.replicate 50000 "1") ++ "]\n" && err == "" && code == 0)
    "a pretty-printed text of 250 kB is not read as one text"
  let (out, err, code) ← run [] (String.join (List.replicate 30000 ("\x1e" ++ line))).toUTF8
  expect (out == String.join (List.replicate 30000 "\x1e{\"a\":null,\"b\":[1,2.5,\"x\"]}\n") && err == "" && code == 0)
    "30000 elements are not each written canonically"

def main := SoftwareChallenge.testsMain
