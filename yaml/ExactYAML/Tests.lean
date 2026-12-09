module

import ExactYAML.Solution
import ExactJSON.ShapesDerived
import SoftwareChallenge.Tests
meta import ExactYAML.Solution
meta import ExactJSON.ShapesDerived
meta import SoftwareChallenge

open ExactJSON ExactJSON.YAML

public section

/-- The JSON text of the value that the YAML text holds, read within depth `d`; none when it is refused. -/
def readsWithin (d : Nat) (s : String) : Option String := (read d s.toUTF8).toOption.map Value.render

/-- The JSON text of the value that the YAML text holds, read within depth 1000; none when it is refused. -/
def reads (s : String) : Option String := readsWithin 1000 s

/-- Why the bytes are refused, as `exactyaml` writes it; none when they are read. -/
def why (b : ByteArray) : Option String :=
  match read 1000 b with
  | .ok _ => none
  | .error e => some e.text

/-- `n` copies of `s`. -/
def copies (n : Nat) (s : String) : String := String.join (List.replicate n s)

-- Documents: with or without `---` and `...`, the node after `---` on its line, comments, and nothing after.
#guard reads "a: 1\n" == some "{\"a\":1}"
#guard reads "a: 1" == some "{\"a\":1}"
#guard reads "---\na: 1\n" == some "{\"a\":1}"
#guard reads "--- 1\n" == some "1"
#guard reads "---\n" == some "null"
#guard reads "--- # nothing\n" == some "null"
#guard reads "---\n...\n" == some "null"
#guard reads "a: 1\n...\n" == some "{\"a\":1}"
#guard reads "---\na: 1\n...\n# done\n...\n" == some "{\"a\":1}"
#guard reads "# head\n\na: 1 # trailing\n  # indented\n# tail\n" == some "{\"a\":1}"
#guard reads "a: b#c\n" == some "{\"a\":\"b#c\"}"
#guard reads "a: b c # d\n" == some "{\"a\":\"b c\"}"
#guard reads "" == none
#guard reads "# only a comment\n" == none
#guard reads "a: 1\n---\nb: 2\n" == none
#guard reads "a: 1\n...\nb: 2\n" == none
#guard reads "a: 1\n...\n---\nb: 2\n" == none
#guard reads "%YAML 1.2\n---\na: 1\n" == none

-- A byte order mark, CR LF and lone CR line breaks, and tabs as separation, not as indentation.
#guard reads "\uFEFFa: 1\n" == some "{\"a\":1}"
#guard reads "\uFEFF# c\n---\n1\n" == some "1"
#guard reads "a: \uFEFF1\n" == none
#guard reads "a: 1\r\nb:\r\n  - x\r\n" == some "{\"a\":1,\"b\":[\"x\"]}"
#guard reads "a: 1\rb: 2\r" == some "{\"a\":1,\"b\":2}"
#guard reads "a: |\r\n  x\r\n  y\r\n" == some "{\"a\":\"x\\ny\\n\"}"
#guard reads "a:\t1\n" == some "{\"a\":1}"
#guard reads "-\t1\n" == some "[1]"
#guard reads "a:\n\tb: 1\n" == none

-- Block mappings: keys plain or quoted, values on the line or the lines after it, empty values null.
#guard reads "b: 1\na: two\nc:\n  d: true\n" == some "{\"a\":\"two\",\"b\":1,\"c\":{\"d\":true}}"
#guard reads "a:\nb: 2\n" == some "{\"a\":null,\"b\":2}"
#guard reads "a:\n  1\n" == some "{\"a\":1}"
#guard reads "a : b\n" == some "{\"a\":\"b\"}"
#guard reads "\"a b\": 1\n'c': 2\n'': 3\n" == some "{\"\":3,\"a b\":1,\"c\":2}"
#guard reads "key: value\n  # indented comment\nother: 2\n" == some "{\"key\":\"value\",\"other\":2}"
#guard reads "a:b\n" == some "\"a:b\""
#guard reads "a:\n1\n" == none
#guard reads "a: 1\n b: 2\n" == none
#guard reads "a: b: c\n" == none
#guard reads "a: - b\n" == none
#guard reads "\"a\":b\n" == none

-- Keys that repeat, that are not strings, empty keys and `?` keys are refused.
#guard reads "a: 1\na: 2\n" == none
#guard reads "a: 1\n\"a\": 2\n" == none
#guard reads "1: a\n" == none
#guard reads "true: a\n" == none
#guard reads "null: a\n" == none
#guard reads "\"1\": a\n" == some "{\"1\":\"a\"}"
#guard reads ": a\n" == none
#guard reads "? a\n: b\n" == none
#guard reads "[a, b]: c\n" == none

-- A block key and the white space after it take at most 1024 characters, its indentation apart; flow keys have no
-- such bound.
#guard reads (copies 1024 "k" ++ ": 1\n") == some ("{\"" ++ copies 1024 "k" ++ "\":1}")
#guard reads (copies 1025 "k" ++ ": 1\n") == none
#guard reads (copies 1023 "k" ++ " : 1\n") == some ("{\"" ++ copies 1023 "k" ++ "\":1}")
#guard reads (copies 1024 "k" ++ " : 1\n") == none
#guard reads ("\"" ++ copies 1022 "k" ++ "\": 1\n") == some ("{\"" ++ copies 1022 "k" ++ "\":1}")
#guard reads ("\"" ++ copies 1023 "k" ++ "\": 1\n") == none
#guard reads ("a:\n  " ++ copies 1024 "k" ++ ": 1\n") == some ("{\"a\":{\"" ++ copies 1024 "k" ++ "\":1}}")
#guard reads ("a:\n  " ++ copies 1025 "k" ++ ": 1\n") == none
#guard reads ("{" ++ copies 2000 "k" ++ ": 1}\n") == some ("{\"" ++ copies 2000 "k" ++ "\":1}")

-- Block sequences, compact ones, and sequences under a key at its indentation.
#guard reads "- a\n- b\n" == some "[\"a\",\"b\"]"
#guard reads "-\n- b\n-\n" == some "[null,\"b\",null]"
#guard reads "-\n  x\n" == some "[\"x\"]"
#guard reads "- a: 1\n  b: 2\n- c\n" == some "[{\"a\":1,\"b\":2},\"c\"]"
#guard reads "-   a: 1\n    b: 2\n" == some "[{\"a\":1,\"b\":2}]"
#guard reads "- - a\n  - b\n- - c\n" == some "[[\"a\",\"b\"],[\"c\"]]"
#guard reads "a:\n- 1\n- 2\nb: 3\n" == some "{\"a\":[1,2],\"b\":3}"
#guard reads "a:\n  - 1\n  - 2\n" == some "{\"a\":[1,2]}"
#guard reads "-a\n" == some "\"-a\""
#guard reads "- a\n - b\n" == none
#guard reads "- a: 1\n   b: 2\n" == none

-- Flow collections, across lines when indented more than their block, with a comma after the last entry.
#guard reads "[1, two, \"three\", 'four']\n" == some "[1,\"two\",\"three\",\"four\"]"
#guard reads "{b: 1, a: [2, 3]}\n" == some "{\"a\":[2,3],\"b\":1}"
#guard reads "[[1, [2]], {a: {b: c}}]\n" == some "[[1,[2]],{\"a\":{\"b\":\"c\"}}]"
#guard reads "[]\n" == some "[]"
#guard reads "[ ]\n" == some "[]"
#guard reads "{}\n" == some "{}"
#guard reads "[1, 2,]\n" == some "[1,2]"
#guard reads "{a: 1,}\n" == some "{\"a\":1}"
#guard reads "[1,\n2]\n" == some "[1,2]"
#guard reads "a: [1,\n  2]\n" == some "{\"a\":[1,2]}"
#guard reads "a: [1, # one\n  2]\n" == some "{\"a\":[1,2]}"
#guard reads "a: [1,\n2]\n" == none
#guard reads "{\"a\":1}\n" == some "{\"a\":1}"
#guard reads "{\"a\":b, c: d}\n" == some "{\"a\":\"b\",\"c\":\"d\"}"
#guard reads "{a : b}\n" == some "{\"a\":\"b\"}"
#guard reads "[1, 2\n" == none

-- Flow pairs in a sequence, empty flow values and keys, keys that repeat or are not strings are refused.
#guard reads "[a: b]\n" == none
#guard reads "[\"a\":b]\n" == none
#guard reads "[1, , 2]\n" == none
#guard reads "[, 1]\n" == none
#guard reads "{a: }\n" == none
#guard reads "{a}\n" == none
#guard reads "{a:1}\n" == none
#guard reads "{: 1}\n" == none
#guard reads "{a: 1, a: 2}\n" == none
#guard reads "{1: a}\n" == none

-- Literal block scalars: chomping, indentation indicators, and the comments after them.
#guard reads "a: |\n  x\n  y\n" == some "{\"a\":\"x\\ny\\n\"}"
#guard reads "a: |-\n  x\n\n" == some "{\"a\":\"x\"}"
#guard reads "a: |+\n  x\n\n" == some "{\"a\":\"x\\n\\n\"}"
#guard reads "a: |\n  x\n\n\n" == some "{\"a\":\"x\\n\"}"
#guard reads "a: |\n\n  x\n   y\n" == some "{\"a\":\"\\nx\\n y\\n\"}"
#guard reads "a: |2\n    x\n" == some "{\"a\":\"  x\\n\"}"
#guard reads "a: |-2\n    x\n" == some "{\"a\":\"  x\"}"
#guard reads "a: |2-\n    x\n" == some "{\"a\":\"  x\"}"
#guard reads "a: |\n  x\n # c\nb: 1\n" == some "{\"a\":\"x\\n\",\"b\":1}"
#guard reads "a: |\n  x\n  # not a comment\n" == some "{\"a\":\"x\\n# not a comment\\n\"}"
#guard reads "a: |\n" == some "{\"a\":\"\"}"
#guard reads "- |\n x\n- y\n" == some "[\"x\\n\",\"y\"]"
#guard reads "--- |\n  x\n" == some "\"x\\n\""
#guard reads "|\n x\n" == some "\"x\\n\""
#guard reads "--- |1\n x\n" == none
#guard reads "a: |\n  x" == none
#guard reads "a: >\n  x\n" == none

-- Plain scalars by the core schema; infinities and not-a-number are refused, but not when quoted.
#guard reads "[~, null, Null, NULL, nUll]\n" == some "[null,null,null,null,\"nUll\"]"
#guard reads "[true, True, TRUE, tRUE, false, False, FALSE, yes, no, on, off]\n" ==
  some "[true,true,true,\"tRUE\",false,false,false,\"yes\",\"no\",\"on\",\"off\"]"
#guard reads "[0, -0, +12, 012, 08, 0o17, 0x1F, 0x1f, 0o8, 0x, -0x1, 1_000]\n" ==
  some "[0,0,12,12,8,15,31,31,\"0o8\",\"0x\",\"-0x1\",\"1_000\"]"
#guard reads "[1.5, -.5, +.5, 1., 1e3, 1E+3, .5e-1, -0.0, 1e-7, 2.5e20, 1e, .]\n" ==
  some "[1.5,-0.5,0.5,1.0,1e3,1e3,5e-2,0.0,1e-7,25e19,\"1e\",\".\"]"
#guard ["-0.0", "-.0", "+0.0", "-0e5", "0.000"].all fun s =>
  (read 1000 (s ++ "\n").toUTF8).toOption == some (.decimal ⟨0, 0, by decide⟩)
#guard reads "123456789012345678901234567890\n" == some "123456789012345678901234567890"
#guard reads "a: .inf\n" == none
#guard reads "[-.Inf]\n" == none
#guard reads "[.NaN]\n" == none
#guard reads "a: '.inf'\n" == some "{\"a\":\".inf\"}"
#guard reads "['1', \"true\", 'null']\n" == some "[\"1\",\"true\",\"null\"]"

-- Quoted scalars on one line, with JSON's escapes and YAML's.
#guard reads "\"a\\tb\\u00e9\\n\\x41\\U0001F600\\/\\\"\\\\\"\n" == some "\"a\\tbé\\nA😀/\\\"\\\\\""
#guard reads "'it''s'\n" == some "\"it's\""
#guard reads "\"\\.\"\n" == none
#guard reads "\"a\n b\"\n" == none

-- Anchors, aliases, tags, directives, scalars over more than one line are refused.
#guard reads "a: &x 1\n" == none
#guard reads "a: *x\n" == none
#guard reads "a: !!str 1\n" == none
#guard reads "!!map {}\n" == none
#guard reads "%TAG ! tag:example.com,2000:\n---\n1\n" == none
#guard reads "a: b\n  c\n" == none
#guard reads "a\nb\n" == none

-- Depth: exactly at the bound, and one past it, in block and flow.
#guard readsWithin 2 "- - 1\n" == some "[[1]]"
#guard readsWithin 1 "- - 1\n" == none
#guard readsWithin 2 "a:\n  b: 1\n" == some "{\"a\":{\"b\":1}}"
#guard readsWithin 1 "a:\n  b: 1\n" == none
#guard readsWithin 3 "[[[1]]]\n" == some "[[[1]]]"
#guard readsWithin 2 "[[[1]]]\n" == none
#guard readsWithin 2 "a: {b: []}\n" == none
#guard readsWithin 3 "a: {b: []}\n" == some "{\"a\":{\"b\":[]}}"
#guard readsWithin 0 "a\n" == some "\"a\""
#guard readsWithin 0 "[]\n" == none

/-- What a YAML text decodes to as a point, as the JSON text of the point, or the error. -/
def point (s : String) : String :=
  match read 100 s.toUTF8 with
  | .error e => e.text
  | .ok v =>
    match (fromValue? v : Except String Example.Point) with
    | .ok p => (toValue p).render
    | .error message => message

-- A derived type decodes from YAML as `fromValue?` decodes it from the value JSON holds.
#guard point "# a point\nx: 1\ny: -2\nlabel: origin\n" == "{\"label\":\"origin\",\"x\":1,\"y\":-2}"
#guard point "{x: 1, y: -2}\n" == "{\"x\":1,\"y\":-2}"
#guard point "x: 1\ny: [2]\n" == "y: expected an integer, found array [2]"

/-- What a refusal says of a document outside the subset, or nested deeper than `d`. -/
def outside (d : Nat) : String :=
  s!"the document is not in the subset of YAML that this reader reads, or nests deeper than {d}"

-- Why a text is refused, at the byte it concerns.
#guard why "".toUTF8 == some "at byte 0: the text holds no document"
#guard why "# only a comment\n".toUTF8 == some "at byte 17: the text holds no document"
#guard why "a: 1\n---\nb: 2\n".toUTF8 == some "at byte 5: the text goes on after its document"
#guard why "# c\na: &x 1\n".toUTF8 == some s!"at byte 4: {outside 1000}"
#guard why "%YAML 1.2\n---\na: 1\n".toUTF8 ==
  some s!"at byte 0: {outside 1000}"
#guard (match read 1 "[[1]]".toUTF8 with | .error e => e.text | .ok _ => "") ==
  s!"at byte 0: {outside 1}"
#guard why ⟨#[97, 58, 32, 0xFF, 10]⟩ == some "at byte 3: not UTF-8"
#guard why ⟨#[97, 58, 32, 0xE2, 0x82, 10]⟩ == some "at byte 5: not UTF-8"
#guard why ⟨#[97, 58, 32, 0xE2, 0x82]⟩ == some "at byte 5: not UTF-8"

-- Cases of the YAML test suite (https://github.com/yaml/yaml-test-suite), by id: FQ7F, 6JQW, A6F9 and AZ63 are
-- read as their in.json; 236B, 4HVU, 9KBC, 6JTT, CML9, 2G84/00, 55WF and 9MMA are errors.
#guard reads "- Mark McGwire\n- Sammy Sosa\n- Ken Griffey\n" == some "[\"Mark McGwire\",\"Sammy Sosa\",\"Ken Griffey\"]"
#guard reads "# ASCII Art\n--- |\n  \\//||\\/||\n  // ||  ||__\n" == some "\"\\\\//||\\\\/||\\n// ||  ||__\\n\""
#guard reads "strip: |-\n  text\nclip: |\n  text\nkeep: |+\n  text\n" ==
  some "{\"clip\":\"text\\n\",\"keep\":\"text\\n\",\"strip\":\"text\"}"
#guard reads "one:\n- 2\n- 3\nfour: 5\n" == some "{\"four\":5,\"one\":[2,3]}"
#guard reads "foo:\n  bar\ninvalid\n" == none
#guard reads "key:\n   - ok\n   - also ok\n  - wrong\n" == none
#guard reads "--- key1: value1\n    key2: value2\n" == none
#guard reads "---\n[ [ a, b, c ]\n" == none
#guard reads "key: [ word1\n#  xxx\n  word2 ]\n" == none
#guard reads "--- |0\n" == none
#guard reads "---\n\"\\.\"\n" == none
#guard reads "%YAML 1.2\n" == none

/-- A JSON text of `n` objects, with spaces and line breaks. -/
def jsonObjects (n : Nat) : String :=
  "[\n" ++ ",\n".intercalate ((List.range n).map fun i =>
    s!"  \{\"id\": {i}, \"name\": \"n{i}\", \"tags\": [\"a\", \"b\"], \"v\": {i}.5e-3, \"ok\": {i % 2 == 0}}") ++
    "\n]\n"

/-- Fails with the message unless the condition holds. -/
def expect (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- The JSON text of the value that the YAML text holds, read within depth 1000, or an error. -/
def readText (s : String) : IO String :=
  match read 1000 s.toUTF8 with
  | .ok v => pure v.render
  | .error e => throw (IO.userError e.text)

/-- `[0,1,…,n-1]`. -/
def upTo (n : Nat) : String := "[" ++ ",".intercalate ((List.range n).map toString) ++ "]"

/-- Large block and flow collections, of 10⁵ entries, are read. -/
@[tests] def largeCollections : IO Unit := do
  let n := 100000
  let sorted := ((List.range n).map fun i => (s!"k{i}", i)).mergeSort fun a b => decide (a.1 ≤ b.1)
  let table := "{" ++ ",".intercalate (sorted.map fun (k, i) => s!"\"{k}\":{i}") ++ "}"
  expect ((← readText (String.join ((List.range n).map fun i => s!"k{i}: {i}\n"))) == table) "the block mapping"
  expect ((← readText ("{" ++ ", ".intercalate ((List.range n).map fun i => s!"k{i}: {i}") ++ "}\n")) == table)
    "the flow mapping"
  expect ((← readText (String.join ((List.range n).map fun i => s!"- {i}\n"))) == upTo n) "the block sequence"
  expect ((← readText (upTo n ++ "\n")) == upTo n) "the flow sequence"
  let nested ← readText (String.join ((List.range n).map fun i => s!"k{i}:\n  a: {i}\n  b: [1, 2]\n"))
  expect (nested.startsWith "{\"k0\":{\"a\":0,\"b\":[1,2]},\"k1\":{\"a\":1,\"b\":[1,2]}") "the nested mappings"
  let seqs ← readText (String.join ((List.range n).map fun i => s!"k{i}:\n- {i}\n- x\n"))
  expect (seqs.startsWith "{\"k0\":[0,\"x\"],\"k1\":[1,\"x\"],\"k10\":[10,\"x\"]") "the sequences under keys"

/-- Large scalars, of 10⁶ characters, a literal scalar of 10⁵ lines and integers of 10⁵ digits are read. -/
@[tests] def largeScalars : IO Unit := do
  let a := copies 1000000 "a"
  let quoted := "\"" ++ a ++ "\""
  expect ((← readText (a ++ "\n")) == quoted) "the plain scalar"
  expect ((← readText (quoted ++ "\n")) == quoted) "the double-quoted scalar"
  expect ((← readText ("'" ++ a ++ "'\n")) == quoted) "the single-quoted scalar"
  expect ((← readText ("|\n" ++ copies 100000 "  line of text\n")) == "\"" ++ copies 100000 "line of text\\n" ++ "\"")
    "the literal scalar"
  expect ((← readText (copies 100000 "# comment\n" ++ "a: 1\n")) == "{\"a\":1}") "the comment lines"
  expect ((← readText (copies 100000 "1" ++ "\n")) == copies 100000 "1") "the integer"
  expect ((← readText ("0x" ++ copies 100000 "f" ++ "\n")) == (Value.integer (16 ^ 100000 - 1)).render)
    "the hexadecimal integer"
  expect ((← readText ("0o" ++ copies 100000 "7" ++ "\n")) == (Value.integer (8 ^ 100000 - 1)).render)
    "the octal integer"

/-- Nesting exactly 1000 deep is read, in block and flow, and 1001 deep is refused. -/
@[tests] def deepNesting : IO Unit := do
  let flow (k : Nat) := copies k "[" ++ copies k "]" ++ "\n"
  let block (k : Nat) := copies (k - 1) "- " ++ "[]\n"
  let keys (k : Nat) :=
    String.join ((List.range (k - 1)).map fun i => copies i " " ++ "k:\n") ++ copies (k - 1) " " ++ "k: 1\n"
  for (name, text) in [("flow sequence", flow), ("block sequence", block), ("block mapping", keys)] do
    expect (((read 1000 (text 1000).toUTF8).toOption.map Value.depth) == some 1000) s!"the {name} 1000 deep"
    expect (why (text 1001).toUTF8 == some s!"at byte 0: {outside 1000}") s!"the {name} 1001 deep"

/-- A JSON text of more than a megabyte is read as ExactJSON reads it. -/
@[tests] def largeJson : IO Unit := do
  let b := (jsonObjects 16000).toUTF8
  expect (b.size > 1000000) "the text has more than a megabyte"
  match (Value.reader 1000).run b, read 1000 b with
  | .ok v, .ok w => expect (v.render == w.render) "the JSON text is read as ExactJSON reads it"
  | _, _ => throw (IO.userError "the JSON text is refused")

def main := SoftwareChallenge.testsMain
