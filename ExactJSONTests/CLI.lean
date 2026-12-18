module

public import ExactJSON.CLI.Program
public import ExactJSON.Solution
public import ExactJSONTests.Common
meta import ExactJSON.CLI.Program
meta import ExactJSON.Solution
meta import ExactJSONTests.Common

open ExactJSON ExactJSON.CLI

public section

def shownPart : Except (FrameError ReadError) String → String
  | .ok text => text
  | .error e => s!"error: {e.text ReadError.text}"

def shown (s : String) : Array String := (normalizer.run s.toUTF8).map shownPart

def meant (b : ByteArray) : Array String := (output (Value.reader maxDepth).run Value.render b).map shownPart

def nested (d : Nat) (s : String) : String :=
  String.ofList (List.replicate d '[') ++ s ++ String.ofList (List.replicate d ']')

def refusedByte (offset : Nat) : String := s!"error: at byte {offset}: no JSON text goes on with this byte"

def refusedDeep (offset : Nat) : String := s!"error: at byte {offset}: values nested deeper than 1000 are refused"

#guard shown "" == #[]
#guard shown "\x1e1\n\x1e[2, 3]\n" == #["\x1e1\n", "\x1e[2,3]\n"]
#guard shown "\x1e {\"b\": 1, \"a\": 2}\n" == #["\x1e{\"a\":2,\"b\":1}\n"]
#guard shown "{\"b\": 1, \"a\": 2}\n[1, 2]\n" == #["{\"a\":2,\"b\":1}\n", "[1,2]\n"]
#guard shown "1\n" == #["1\n"]
#guard shown "{\n  \"b\": [\n    1,\n    2\n  ],\n  \"a\": null\n}\n" == #["{\"a\":null,\"b\":[1,2]}\n"]
#guard shown "\n1\n" == #["1\n"]
#guard shown "\n\n" == #["error: at byte 2: the text ends early"]
#guard shown "  [1, 2]  " == #["[1,2]\n"]
#guard shown "1" == #["1\n"]
#guard shown "[1.50, 2E+3, 1e2]" == #["[1.5,2e3,1e2]\n"]
#guard shown "1\r\n[2]\r\n" == #["1\n", "[2]\n"]
#guard shown "{\r\n  \"a\": 1\r\n}\r\n" == #["{\"a\":1}\n"]
#guard shown "1\nx\n3" == #["1\n", refusedByte 0, "error: no line feed at its end"]
#guard shown "1\n\n2\n" == #["1\n", "error: at byte 0: the text ends early", "2\n"]
#guard shown "1\n[\n]\n" == #["1\n", "error: at byte 1: the text ends early", refusedByte 0]
#guard shown "{\n" == #["error: at byte 2: the text ends early"]
#guard shown "[1,]\n2\n" == #[refusedByte 3]
#guard shown "1 2\n" == #[refusedByte 2]
#guard shown "[\n1,\n]\n" == #[refusedByte 5]
#guard (normalizer.run ⟨#[0xff]⟩).map shownPart == #["error: at byte 0: not UTF-8: no character begins with this byte"]
#guard (normalizer.run ⟨#[0x31, 0x0a, 0x22, 0xff, 0x22, 0x0a]⟩).map shownPart ==
  #["1\n", "error: at byte 1: not UTF-8: no character begins with this byte"]
#guard (normalizer.run ⟨#[0x31, 0x0a, 0x22, 0xc3, 0x0a]⟩).map shownPart ==
  #["1\n", "error: at byte 2: not UTF-8: the text ends inside a character"]
#guard (normalizer.run ⟨#[0x1e, 0x31, 0x0a, 0x1e, 0x22, 0xc3, 0x0a]⟩).map shownPart ==
  #["\x1e1\n", "error: at byte 2: not UTF-8: the text ends inside a character"]
#guard shown "\x1e1\n\x1ex\n\x1e2" == #["\x1e1\n", refusedByte 0, "error: no line feed at its end"]
#guard shown "\x1e" == #["error: no line feed at its end"]
#guard shown "\x1e1\n\x1e\n" == #["\x1e1\n", "error: at byte 0: the text ends early"]
#guard shown (nested 1000 "") == #[nested 1000 "" ++ "\n"]
#guard shown (nested 1001 "") == #[refusedDeep 1000]
#guard shown (nested 1000 "" ++ "\n" ++ nested 1000 "" ++ "\n") == #[nested 1000 "" ++ "\n", nested 1000 "" ++ "\n"]
#guard shown ("1\n" ++ nested 1001 "" ++ "\n") == #["1\n", refusedDeep 1000]
#guard shown ("\x1e" ++ nested 1000 "1" ++ "\n") == #["\x1e" ++ nested 1000 "1" ++ "\n"]
#guard shown ("\x1e" ++ nested 1001 "1" ++ "\n") == #[refusedDeep 1000]
#guard ["", "\x1e1\n\x1ex\n\x1e2", "1\nx\n3", "{\n  \"a\": 1\n}\n", "  [1, 2]  ", "1\r\n[2]\r\n", "\n1\n", "[1,]\n2\n",
    nested 1001 ""].all fun s => shown s == meant s.toUTF8

def inChunks (n : Nat) (b : ByteArray) : Array String := Id.run do
  let mut state := normalizer.start
  let mut parts := #[]
  for i in [0:(b.size + n - 1) / n] do
    let (next, more) := normalizer.feed state (b.extract (i * n) ((i + 1) * n))
    state := next
    parts := parts ++ more.map shownPart
  return parts ++ (normalizer.finish state).toArray.map shownPart

def samples : List String :=
  ["", "1", "1\n", "\n", "\n1\n", "1\n2\n3", "1\nx\n3\n", "{\n  \"a\": [1, 2],\n  \"b\": \"é\"\n}\n",
    "{\"a\": [1, 2]}\r\n{\"b\": \"\\u00e9\"}\r\n", "\x1e1\n\x1e{\"a\": 2}\n\x1ex\n\x1e", "\x1e", "[1,]\n2\n",
    "[" ++ ",".intercalate (List.replicate 3000 "1") ++ "]\n" ++ nested 50 "" ++ "\n",
    "\"" ++ String.ofList (List.replicate 70000 'a') ++ "\"", nested 1000 "" ++ "\n" ++ nested 1001 "" ++ "\n"]

def anyChunks : IO Unit := do
  for s in samples do
    let b := s.toUTF8
    let whole := shown s
    unless whole == meant b do throw (IO.userError s!"{s.take 40}: {whole} is not what the statement says")
    for n in [1, 2, 3, 7, 64, 4096, 65536] do
      unless inChunks n b == whole do
        throw (IO.userError s!"{s.take 40}: in chunks of {n} bytes, the parts are {inChunks n b}, not {whole}")

#eval anyChunks
