import ExactJSON
import ExactJSON.CLI.Program
import ExactJSON.RPC.Demo
import ExactJSONTests.Common
import ExactJSONTests.Random

/-!
# The checks of the program

`lake test` runs `main` here on the `exactjson` that it builds, so that these checks run the compiled program as its
users do: what each mode writes, reports and returns, on inputs of megabytes, of 10⁵ entries and at the depth limit,
and on random values. The checks of the other modules of `Tests` run, interpreted, as they build.
-/

open ExactJSON

namespace ProgramChecks

/-- What a run of `exactjson` wrote to standard output and to standard error, and its exit status. -/
structure Ran where
  out : String
  err : String
  code : UInt32

/-- Writes the bytes to the handle, which closes when it is let go of. -/
def feed (h : IO.FS.Handle) (b : ByteArray) : IO Unit := do
  h.write b
  h.flush

/-- The text that a run wrote, which is UTF-8. -/
def written (t : Task (Except IO.Error ByteArray)) : IO String := do
  match String.fromUTF8? (← IO.ofExcept t.get) with
  | some s => pure s
  | none => throw (IO.userError "the program wrote bytes that are not UTF-8")

/-- Runs `exe` with the arguments on the bytes, reading what it writes as it runs, so that no pipe fills. -/
def run (exe : String) (args : List String) (input : ByteArray) : IO Ran := do
  let (stdin, child) ← (← IO.Process.spawn
    { cmd := exe, args := args.toArray, stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
  let out ← IO.asTask child.stdout.readBinToEnd .dedicated
  let err ← IO.asTask child.stderr.readBinToEnd .dedicated
  feed stdin input
  let code ← child.wait
  return { out := ← written out, err := ← written err, code }

/-- What `exactjson` with the arguments writes for the text, when it returns 0 and reports nothing; else a failure
that shows the start of what it reported. -/
def converted (exe : String) (args : List String) (s : String) : IO String := do
  let r ← run exe args s.toUTF8
  unless r.code == 0 && r.err == "" do
    throw (IO.userError s!"exactjson {" ".intercalate args} returned {r.code}: {r.err.take 300}")
  return r.out

/-- `2 ^ k` copies of `s`. -/
def doubled (s : String) : Nat → String
  | 0 => s
  | k + 1 => let t := doubled s k; t ++ t

/-- Why `exactjson` refuses a byte that no JSON text goes on with, at `offset`. -/
def refusedAt (offset : Nat) : String := s!"at byte {offset}: no JSON text goes on with this byte"

/-- The depth of the value of a JSON text that `exactjson` wrote. -/
def depthOf (text : String) : Option Nat := ((Value.reader 100000).run text.toUTF8).toOption.map Value.depth

/-! ## JSON -/

/-- `exactjson` numbers the parts that have no value, by their place among all parts, says why each has none, and
returns 1 when there is one; it returns 0 when every part has a value, an empty input among them; with arguments
that name no mode, it writes its usage and returns 2. -/
def partsNumbered (exe : String) : IO Unit := do
  let r ← run exe [] "1\nx\n3\n[\n4".toUTF8
  expect (r.out == "1\n3\n") s!"lines: written {r.out}"
  expect (r.err == s!"exactjson: part 2: {refusedAt 0}\nexactjson: part 4: at byte 1: the text ends early\n\
    exactjson: part 5: no line feed at its end\n") s!"lines: reported {r.err}"
  expect (r.code == 1) s!"lines: returned {r.code}"
  let r ← run exe [] "\x1e1\n\x1e2\n\x1ex\n".toUTF8
  expect (r.out == "\x1e1\n\x1e2\n" && r.err == s!"exactjson: part 3: {refusedAt 0}\n" && r.code == 1)
    s!"seq: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe [] "{\n  \"a\": [1,\n}\n".toUTF8
  expect (r.out == "" && r.err == s!"exactjson: part 1: {refusedAt 13}\n" && r.code == 1)
    s!"text: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe [] ("1\n{\"a\": 1, \"a\": 2}\n" ++ copies 1001 "[" ++ copies 1001 "]" ++ "\n").toUTF8
  expect (r.out == "1\n" && r.err == "exactjson: part 2: at byte 11: the table already has this name\n\
    exactjson: part 3: at byte 1000: values nested deeper than 1000 are refused\n" && r.code == 1)
    s!"a name repeated, and a value 1001 deep: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe [] ⟨#[0x31, 0x0a, 0x22, 0xc3, 0x0a]⟩
  expect (r.out == "1\n" && r.err == "exactjson: part 2: at byte 2: not UTF-8: the text ends inside a character\n" &&
    r.code == 1) s!"a line that ends inside a character: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe [] "{\n  \"b\": 1,\n  \"a\": 2\n}\n".toUTF8
  expect (r.out == "{\"a\":2,\"b\":1}\n" && r.err == "" && r.code == 0)
    s!"text: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe [] ByteArray.empty
  expect (r.out == "" && r.err == "" && r.code == 0) s!"empty: written {r.out}, reported {r.err}, returned {r.code}"
  let r ← run exe ["--depth", "5"] ByteArray.empty
  expect (r.out == "" && r.err == CLI.usage && r.code == 2)
    s!"an argument: written {r.out}, reported {r.err}, returned {r.code}"

/-- Inputs of more than one read of 64 KiB: many lines, a long first line, one text across reads, and a sequence. -/
def largeInputs (exe : String) : IO Unit := do
  let line := "{\"b\": [1, 2.50, \"x\"], \"a\": null}\n"
  let out ← converted exe [] (copies 30000 line)
  expect (out == copies 30000 "{\"a\":null,\"b\":[1,2.5,\"x\"]}\n") "30000 lines are not each written canonically"
  let long := "[" ++ ",".intercalate (List.replicate 100000 "1") ++ "]"
  expect ((← converted exe [] (long ++ "\n2\n")) == long ++ "\n2\n") "a first line of 200 kB is not read as a line"
  let pretty := "[\n" ++ ",\n".intercalate (List.replicate 50000 "  1") ++ "\n]\n"
  expect ((← converted exe [] pretty) == "[" ++ ",".intercalate (List.replicate 50000 "1") ++ "]\n")
    "a pretty-printed text of 250 kB is not read as one text"
  let out ← converted exe [] (copies 30000 ("\x1e" ++ line))
  expect (out == copies 30000 "\x1e{\"a\":null,\"b\":[1,2.5,\"x\"]}\n")
    "30000 elements are not each written canonically"

/-- A string of `n` bytes `a`, quoted; with a control character at the byte `bad` of the string, when `bad < n`. -/
def longString (n : Nat) (bad : Nat := n) : String :=
  if bad < n then "\"".pushn 'a' bad ++ "\x01" ++ "".pushn 'a' (n - bad - 1) ++ "\"" else "\"".pushn 'a' n ++ "\""

/-- Lines and elements of 24 MiB are written, and one with a control character is refused at it; a last part with
no line feed is reported; and 4 Mi lines, and 4 Mi elements, are written. -/
def framedAtScale (exe : String) : IO Unit := do
  let n := 24 * 1024 * 1024
  let long := longString n
  expect ((← converted exe [] (long ++ "\n")) == long ++ "\n") "a line of 24 MiB is not written"
  expect ((← converted exe [] ("\x1e" ++ long ++ "\n")) == "\x1e" ++ long ++ "\n") "an element of 24 MiB is not written"
  for (framing, start) in [("line", ""), ("element", "\x1e")] do
    let r ← run exe [] (start ++ longString n (n - 5) ++ "\n").toUTF8
    expect (r.out == "" && r.err == s!"exactjson: part 1: {refusedAt (n - 4)}\n" && r.code == 1)
      s!"a long {framing} with a control character: reported {r.err.take 300}, returned {r.code}"
  let r ← run exe [] ("1\n" ++ long).toUTF8
  expect (r.out == "1\n" && r.err == "exactjson: part 2: no line feed at its end\n" && r.code == 1)
    s!"a last line without a line feed: reported {r.err}, returned {r.code}"
  let r ← run exe [] ("\x1e" ++ long).toUTF8
  expect (r.out == "" && r.err == "exactjson: part 1: no line feed at its end\n" && r.code == 1)
    s!"an element without a line feed: reported {r.err}, returned {r.code}"
  let many := doubled "1\n" 22
  expect ((← converted exe [] many) == many) "4 Mi lines are not written"
  let many := doubled "\x1e1\n" 22
  expect ((← converted exe [] many) == many) "4 Mi elements are not written"

/-! ## YAML -/

/-- `[0,1,…,n-1]`. -/
def upTo (n : Nat) : String := "[" ++ ",".intercalate ((List.range n).map toString) ++ "]"

/-- The JSON text of the table of the keys `k0` to `k(n-1)`, each of its number. -/
def keysUpTo (n : Nat) : String :=
  let sorted := ((List.range n).map fun i => (s!"k{i}", i)).mergeSort fun a b => decide (a.1 ≤ b.1)
  "{" ++ ",".intercalate (sorted.map fun (k, i) => s!"\"{k}\":{i}") ++ "}"

/-- Large block and flow collections, of 10⁵ entries, are read. -/
def yamlCollections (exe : String) : IO Unit := do
  let n := 100000
  let yaml := converted exe ["yaml"]
  let table := keysUpTo n ++ "\n"
  expect ((← yaml (String.join ((List.range n).map fun i => s!"k{i}: {i}\n"))) == table) "the block mapping"
  expect ((← yaml ("{" ++ ", ".intercalate ((List.range n).map fun i => s!"k{i}: {i}") ++ "}\n")) == table)
    "the flow mapping"
  expect ((← yaml (String.join ((List.range n).map fun i => s!"- {i}\n"))) == upTo n ++ "\n") "the block sequence"
  expect ((← yaml (upTo n ++ "\n")) == upTo n ++ "\n") "the flow sequence"
  let nested ← yaml (String.join ((List.range n).map fun i => s!"k{i}:\n  a: {i}\n  b: [1, 2]\n"))
  expect (nested.startsWith "{\"k0\":{\"a\":0,\"b\":[1,2]},\"k1\":{\"a\":1,\"b\":[1,2]}") "the nested mappings"
  let seqs ← yaml (String.join ((List.range n).map fun i => s!"k{i}:\n- {i}\n- x\n"))
  expect (seqs.startsWith "{\"k0\":[0,\"x\"],\"k1\":[1,\"x\"],\"k10\":[10,\"x\"]") "the sequences under keys"

/-- Large scalars, of 10⁶ characters, a literal scalar of 10⁵ lines and integers of 10⁵ digits are read. -/
def yamlScalars (exe : String) : IO Unit := do
  let yaml := converted exe ["yaml"]
  let a := copies 1000000 "a"
  let quoted := "\"" ++ a ++ "\"\n"
  expect ((← yaml (a ++ "\n")) == quoted) "the plain scalar"
  expect ((← yaml ("\"" ++ a ++ "\"\n")) == quoted) "the double-quoted scalar"
  expect ((← yaml ("'" ++ a ++ "'\n")) == quoted) "the single-quoted scalar"
  expect ((← yaml ("|\n" ++ copies 100000 "  line of text\n")) == "\"" ++ copies 100000 "line of text\\n" ++ "\"\n")
    "the literal scalar"
  expect ((← yaml (copies 100000 "# comment\n" ++ "a: 1\n")) == "{\"a\":1}\n") "the comment lines"
  expect ((← yaml (copies 100000 "1" ++ "\n")) == copies 100000 "1" ++ "\n") "the integer"
  expect ((← yaml ("0x" ++ copies 100000 "f" ++ "\n")) == toString (16 ^ 100000 - 1) ++ "\n") "the hexadecimal integer"
  expect ((← yaml ("0o" ++ copies 100000 "7" ++ "\n")) == toString (8 ^ 100000 - 1) ++ "\n") "the octal integer"

/-- Nesting exactly 1000 deep is read, in block and flow, and 1001 deep is refused. -/
def yamlNesting (exe : String) : IO Unit := do
  let flow (k : Nat) := copies k "[" ++ copies k "]" ++ "\n"
  let block (k : Nat) := copies (k - 1) "- " ++ "[]\n"
  let keys (k : Nat) :=
    String.join ((List.range (k - 1)).map fun i => copies i " " ++ "k:\n") ++ copies (k - 1) " " ++ "k: 1\n"
  for (name, text) in [("flow sequence", flow), ("block sequence", block), ("block mapping", keys)] do
    expect (depthOf (← converted exe ["yaml"] (text 1000)) == some 1000) s!"the {name} 1000 deep"
    let r ← run exe ["yaml"] (text 1001).toUTF8
    expect (r.out == "" && r.code == 1 && r.err == "exactjson yaml: at byte 0: the document is not in the subset of \
      YAML that this reader reads, or nests deeper than 1000\n") s!"the {name} 1001 deep: reported {r.err}"

/-- The JSON text of an array of `n` tables, a line each. -/
def jsonObjects (n : Nat) : String :=
  "[\n" ++ ",\n".intercalate ((List.range n).map fun i =>
    s!"  \{\"id\": {i}, \"name\": \"n{i}\", \"tags\": [\"a\", \"b\"], \"v\": {i}.5e-3, \"ok\": {i % 2 == 0}}") ++
    "\n]\n"

/-- A JSON text of more than a megabyte is read as `exactjson` reads it. -/
def yamlJson (exe : String) : IO Unit := do
  let t := jsonObjects 16000
  expect (t.utf8ByteSize > 1000000) "the text has more than a megabyte"
  expect ((← converted exe ["yaml"] t) == (← converted exe [] t)) "the JSON text is not read as exactjson reads it"

/-! ## TOML -/

/-- Tables of 10⁵ key/value pairs, an array of 10⁵ tables, and 10⁵ dotted keys under one table are read. -/
def tomlTables (exe : String) : IO Unit := do
  let n := 100000
  let toml := converted exe ["toml"]
  let members := keysUpTo n
  expect ((← toml (String.join ((List.range n).map fun i => s!"k{i} = {i}\n"))) == members ++ "\n")
    "the key/value pairs"
  expect ((← toml (copies n "[[a]]\n")) == "{\"a\":[" ++ ",".intercalate (List.replicate n "{}") ++ "]}\n")
    "the array of tables"
  expect ((← toml ("[t]\n" ++ String.join ((List.range n).map fun i => s!"a.k{i} = {i}\n"))) ==
    "{\"t\":{\"a\":" ++ members ++ "}}\n") "the dotted keys"
  expect ((← toml ("a = {" ++ ", ".intercalate ((List.range n).map fun i => s!"k{i} = {i}") ++ "}\n")) ==
    "{\"a\":" ++ members ++ "}\n") "the inline table"

/-- Strings of 10⁶ characters, of each kind, and integers of 10⁵ digits, in bases 2, 8, 10 and 16, are read. -/
def tomlScalars (exe : String) : IO Unit := do
  let toml := converted exe ["toml"]
  let a := copies 1000000 "a"
  let table := "{\"s\":\"" ++ a ++ "\"}\n"
  expect ((← toml ("s = \"" ++ a ++ "\"\n")) == table) "the basic string"
  expect ((← toml ("s = '" ++ a ++ "'\n")) == table) "the literal string"
  expect ((← toml ("s = \"\"\"" ++ a ++ "\"\"\"\n")) == table) "the multi-line basic string"
  expect ((← toml ("s = '''" ++ a ++ "'''\n")) == table) "the multi-line literal string"
  expect ((← toml ("s = \"" ++ copies 200000 "\\u00e9\\x41" ++ "\"\n")) == "{\"s\":\"" ++ copies 200000 "éA" ++ "\"}\n")
    "the escapes"
  expect ((← toml ("s = '''\n" ++ copies 100000 "line\r\n" ++ "'''\n")) ==
    "{\"s\":\"" ++ copies 100000 "line\\n" ++ "\"}\n") "the lines"
  let integer (n : Nat) := "{\"n\":" ++ toString n ++ "}\n"
  expect ((← toml ("n = 0b" ++ copies 100000 "1" ++ "\n")) == integer (2 ^ 100000 - 1)) "the binary integer"
  expect ((← toml ("n = 0o" ++ copies 100000 "7" ++ "\n")) == integer (8 ^ 100000 - 1)) "the octal integer"
  expect ((← toml ("n = -" ++ copies 100000 "9" ++ "\n")) == "{\"n\":-" ++ copies 100000 "9" ++ "}\n")
    "the decimal integer"
  expect ((← toml ("n = 0x" ++ copies 100000 "f" ++ "\n")) == integer (16 ^ 100000 - 1)) "the hexadecimal integer"

/-- Nesting exactly 1000 deep is read, and 1001 deep refused, in arrays, inline tables, dotted keys, and headers of
tables and of arrays of tables; and 10⁶ brackets, and keys of 10⁵ names, are refused without exhausting the stack. -/
def tomlNesting (exe : String) : IO Unit := do
  let array (k : Nat) := "a = " ++ copies (k - 1) "[" ++ copies (k - 1) "]" ++ "\n"
  let inline (k : Nat) := "a = " ++ copies (k - 2) "{b = " ++ "{}" ++ copies (k - 2) "}" ++ "\n"
  let dotted (k : Nat) := ".".intercalate (List.replicate k "a") ++ " = 1\n"
  let header (k : Nat) := "[" ++ ".".intercalate (List.replicate (k - 1) "a") ++ "]\n"
  let arrayHeader (k : Nat) := "[[" ++ ".".intercalate (List.replicate (k - 2) "a") ++ "]]\n"
  let deeper (s : String) : IO Bool := do
    let r ← run exe ["toml"] s.toUTF8
    return r.out == "" && r.code == 1 && r.err.startsWith "exactjson toml: at byte " &&
      r.err.endsWith ": nesting deeper than 1000\n"
  for (name, text) in [("array", array), ("inline table", inline), ("dotted key", dotted), ("header", header),
      ("array header", arrayHeader)] do
    expect (depthOf (← converted exe ["toml"] (text 1000)) == some 1000) s!"the {name} 1000 deep"
    expect (← deeper (text 1001)) s!"the {name} 1001 deep"
  expect (← deeper ("a = " ++ copies 1000000 "[")) "the brackets"
  expect (← deeper ("a = " ++ copies 1000000 "{b = ")) "the inline tables"
  expect (← deeper (".".intercalate (List.replicate 100000 "a") ++ " = 1\n")) "the dotted key"
  expect (← deeper ("[" ++ ".".intercalate (List.replicate 100000 "a") ++ "]\n")) "the header"

/-- A TOML text of more than a megabyte is read as `exactjson` reads the JSON text of the same table. -/
def tomlDocument (exe : String) : IO Unit := do
  let n := 16000
  let toml := String.join ((List.range n).map fun i =>
    s!"[[items]]\nid = {i}\nname = \"n{i}\"\ntags = [\"a\", \"b\"]\nv = {i}.5e-3\nok = {i % 2 == 0}\n" ++
      s!"at = 1979-05-27T07:32:00Z\npoint = \{x = {i}, y = -{i}}\n")
  let json := "{\"items\": [\n" ++ ",\n".intercalate ((List.range n).map fun i =>
    s!"  \{\"at\": \"1979-05-27T07:32:00Z\", \"id\": {i}, \"name\": \"n{i}\", \"ok\": {i % 2 == 0}, " ++
      s!"\"point\": \{\"x\": {i}, \"y\": -{i}}, \"tags\": [\"a\", \"b\"], \"v\": {i}.5e-3}") ++ "\n]}\n"
  expect (toml.utf8ByteSize > 1000000) "the text has more than a megabyte"
  expect ((← converted exe ["toml"] toml) == (← converted exe [] json))
    "the TOML text is not read as exactjson reads the JSON text"

/-! ## JSON-RPC 2.0 -/

/-- A session of every kind of line: requests, notifications, batches, a parse error and an empty line. -/
def session : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":{\"minuend\":42,\"subtrahend\":23},\"id\":1}\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":{\"values\":[1,2]}}\n" ++
    "[{\"jsonrpc\":\"2.0\",\"method\":\"sum\",\"params\":{\"values\":[1,2,4]},\"id\":\"é\"},{\"foo\":\"boo\"}]\n" ++
    "{\"jsonrpc\": \"2.0\", \"method\": \"foobar, \"params\": \"bar\", \"baz]\n" ++
    "\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":null}\n"

/-- `exactjson rpc` answers a session as its server does, 10⁴ times over, and returns 1 when the input ends inside a
line, which goes unanswered. -/
def rpcSession (exe : String) : IO Unit := do
  let answers := Id.run ((RPC.serveLines RPC.Demo.handle CLI.maxDepth).run [session.toUTF8])
  expect (answers.size == 5) s!"the session has 5 answers, not {answers.size}"
  let once := String.join (answers.toList.map (· ++ "\n"))
  expect ((← converted exe ["rpc"] (copies 10000 session)) == copies 10000 once) "the sessions are not answered"
  let r ← run exe ["rpc"] (session ++ "{\"jsonrpc\":\"2.0\"").toUTF8
  expect (r.out == once && r.code == 1 &&
    r.err == "exactjson rpc: the input ends inside a line, which goes unanswered\n")
    s!"a last line without a line feed: reported {r.err}, returned {r.code}"

/-- The next line that a handle gives, if it gives one within 10 s. -/
def lineWithin (h : IO.FS.Handle) : IO (Option String) := do
  let line ← IO.asTask h.getLine .dedicated
  for _ in [0:200] do
    if ← IO.hasFinished line then break
    IO.sleep 50
  if ← IO.hasFinished line then return some (← IO.ofExcept line.get) else return none

/-- `exactjson rpc` answers each line as soon as its line feed arrives, while its input stays open, as a client that
waits for each answer before it asks again needs. -/
def rpcInteractive (exe : String) : IO Unit := do
  let (stdin, child) ← (← IO.Process.spawn
    { cmd := exe, args := #["rpc"], stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
  for (minuend, answer) in [(42, 19), (23, 0)] do
    stdin.putStr (s!"\{\"jsonrpc\":\"2.0\",\"method\":\"subtract\"," ++
      s!"\"params\":\{\"minuend\":{minuend},\"subtrahend\":23},\"id\":1}\n")
    stdin.flush
    match ← lineWithin child.stdout with
    | some line =>
      expect (line == s!"\{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":{answer}}\n") s!"the answer is {line}"
    | none =>
      child.kill
      throw (IO.userError "no answer within 10 s to a line whose line feed has arrived")
  feed stdin ByteArray.empty
  let code ← child.wait
  expect (code == 0) s!"exactjson rpc returned {code} at the end of its input"

/-! ## JSON Patch -/

/-- The line of `exactjson patch` that asks for the diff of two values. -/
def diffLine (a b : Value) : String := "{\"from\":" ++ a.render ++ ",\"to\":" ++ b.render ++ "}\n"

/-- The line of `exactjson patch` that asks for what a patch, as its JSON text, makes of a document. -/
def patchLine (doc : Value) (patch : String) : String := "{\"doc\":" ++ doc.render ++ ",\"patch\":" ++ patch ++ "}\n"

/-- The lines that a run of `exactjson patch` wrote, each part one, when it returns 0 and reports nothing. -/
def patched (exe : String) (lines : Array String) : IO (Array String) := do
  let out ← converted exe ["patch"] (String.join lines.toList)
  return ((out.splitOn "\n").dropLast).toArray

/-- The operations of a patch's JSON text. -/
def opsOf (text : String) : Option (Array Operation) := do
  (fromValue? (← ((Value.reader 1000).run text.toUTF8).toOption)).toOption

/-- Random values and their random changes, 10⁴ pairs: the diff of `exactjson patch` patches each into the other,
is empty for a value and itself, is the canonical diff, and reads back as itself; and the diff of a value with a part
replaced is the diff of the part, below its place. -/
def randomDiffs (exe : String) : IO Unit := do
  let mut seed := 20261209
  let mut cases := #[]
  for i in List.range 10000 do
    let ((a, b, ts, y), next) := (do
      let a ← randomValue 4
      let b ← if i % 4 == 0 then randomValue 4 else mutate 4 a
      return (a, b, ← randomPlace 4 a, ← randomValue 2) : StateM Nat _).run seed
    seed := next
    match a.at? ⟨ts⟩, a.replace? ⟨ts⟩ y with
    | some x, some c => cases := cases.push (a, b, ⟨ts⟩, x, y, c)
    | _, _ => throw (IO.userError s!"{a.render} has no part at {(Pointer.mk ts).text}")
  let diffs ← patched exe (cases.flatMap fun (a, b, _, x, y, c) =>
    #[diffLine a b, diffLine b a, diffLine a a, diffLine x y, diffLine a c])
  expect (diffs.size == 5 * cases.size) s!"{diffs.size} diffs for {5 * cases.size} lines"
  let back ← patched exe (cases.mapIdx fun i (a, b, _) =>
    #[patchLine a diffs[5 * i]!, patchLine b diffs[5 * i + 1]!]).flatten
  for h : i in [0:cases.size] do
    let (a, b, p, _, _, _) := cases[i]
    let shown := s!"{a.render} and {b.render}"
    expect (back[2 * i]! == b.render && back[2 * i + 1]! == a.render) s!"the diffs of {shown} do not patch"
    expect (diffs[5 * i + 2]! == "[]") s!"the diff of {a.render} and itself is {diffs[5 * i + 2]!}"
    expect (diffs[5 * i]! == (toValue (a.diffSpec b)).render) s!"the diff of {shown} is not the canonical diff"
    expect ((opsOf diffs[5 * i]!).map (fun ops => (toValue ops).render) == some diffs[5 * i]!)
      s!"the diff of {shown} does not read back as itself"
    expect ((opsOf diffs[5 * i + 3]!).map (fun ops => (toValue (ops.map (·.under p))).render) == some diffs[5 * i + 4]!)
      s!"the diff of {a.render} with its part at {p.text} replaced is not the part's diff below it"

/-- Random patches of random operations, of which more than a quarter apply: `exactjson patch` makes of a document
what the patch's operations make of it in turn, and the diff of what it makes with what it was made of undoes it. -/
def randomPatches (exe : String) : IO Unit := do
  let mut seed := 7396
  let mut cases := #[]
  for _ in List.range 4000 do
    let ((v, ops), next) := (do
      let v ← randomValue 4
      let n ← draw 4
      return (v, (← (List.range n).mapM fun _ => randomOperation v).toArray) : StateM Nat _).run seed
    seed := next
    cases := cases.push (v, ops)
  let lines := cases.map fun (v, ops) => patchLine v (toValue ops).render
  let r ← run exe ["patch"] (String.join lines.toList).toUTF8
  let mut out := ""
  let mut err := ""
  let mut made := #[]
  for h : i in [0:cases.size] do
    let (v, ops) := cases[i]
    match ops.toList.foldlM (fun v op => op.apply v) v with
    | some w =>
      out := out ++ w.render ++ "\n"
      made := made.push (v, ops, w)
    | none => err := err ++ s!"exactjson patch: part {i + 1}: the patch does not apply to the document\n"
  expect (r.out == out && r.err == err && r.code == (if err.isEmpty then 0 else 1))
    "the patches do not make what their operations make in turn"
  expect (made.size > 1000) s!"only {made.size} of the random patches apply"
  let undos ← patched exe (made.map fun (v, _, w) => diffLine w v)
  let back ← patched exe (made.mapIdx fun i (v, ops, _) =>
    patchLine v (toValue (ops ++ (opsOf undos[i]!).getD #[])).render)
  for h : i in [0:made.size] do
    let (v, ops, _) := made[i]
    expect (back[i]! == v.render) s!"the patch {(toValue ops).render} of {v.render}, undone, makes {back[i]!}"

/-- The operations of a diff, as their JSON text. -/
def opsText (ops : List String) : String := "[" ++ ",".intercalate ops ++ "]"

/-- Values of 10⁵ items and of 10⁵ members are diffed, each way, the members that only the second table has being
added at the end; and the diffs of arrays of 2000 items and of tables of 2000 members patch each into the other. -/
def largeDiffs (exe : String) : IO Unit := do
  let n := 100000
  let xs := (List.range n).map fun (i : Nat) => Value.integer i
  let ys := (List.range n).map fun (i : Nat) => Value.integer (if i % 1000 == 0 then -1 else i)
  let replace (k : String) (v : Int) := s!"\{\"op\":\"replace\",\"path\":\"/{k}\",\"value\":{v}}"
  let diffs ← patched exe #[diffLine (.array xs.toArray) (.array ys.toArray),
    diffLine (.array xs.toArray) (.array (xs.take 10).toArray), diffLine (.array xs.toArray) (.array xs.toArray)]
  expect (diffs[0]! == opsText ((List.range (n / 1000)).map fun j => replace (toString (1000 * j)) (-1)))
    "the arrays of 10⁵ items"
  expect (diffs[1]! ==
    opsText ((List.range (n - 10)).reverse.map fun i => s!"\{\"op\":\"remove\",\"path\":\"/{i + 10}\"}"))
    "the shorter array"
  expect (diffs[2]! == "[]") "the array and itself"
  let ms := (List.range n).map fun (i : Nat) => (s!"k{i}", Value.integer i)
  let ns := (List.range n).filterMap fun (i : Nat) =>
    if i % 3 == 0 then none else some (s!"k{i}", Value.integer (if i % 3 == 1 then i else -(i : Int)))
  let sorted := ((List.range n).map fun i => s!"k{i}").mergeSort fun k l => decide (k ≤ l)
  let index (k : String) : Nat := (k.drop 1).toNat!
  let diffs ← patched exe #[diffLine (Value.tableOf ms) (Value.tableOf ns),
    diffLine (Value.tableOf ns) (Value.tableOf ms), diffLine (Value.tableOf ms) (Value.tableOf ms)]
  expect (diffs[0]! == opsText (sorted.filterMap fun k =>
    if index k % 3 == 0 then some s!"\{\"op\":\"remove\",\"path\":\"/{k}\"}"
    else if index k % 3 == 1 then none else some (replace k (-(index k : Int))))) "the tables of 10⁵ members"
  expect (diffs[1]! ==
    opsText ((sorted.filterMap fun k => if index k % 3 == 2 then some (replace k (index k)) else none) ++
    sorted.filterMap fun k =>
      if index k % 3 == 0 then some s!"\{\"op\":\"add\",\"path\":\"/{k}\",\"value\":{index k}}" else none))
    "the tables of 10⁵ members, the other way"
  expect (diffs[2]! == "[]") "the table and itself"
  let small := (List.range 2000).map fun (i : Nat) => Value.integer i
  let a := Value.array small.toArray
  let b := Value.array ((small.mapIdx fun i v => if i % 7 == 0 then .null else v).take 1500).toArray
  let c := Value.tableOf (ms.take 2000)
  let d := Value.tableOf (ns.take 2000)
  let diffs ← patched exe #[diffLine a b, diffLine b a, diffLine c d]
  let back ← patched exe #[patchLine a diffs[0]!, patchLine b diffs[1]!, patchLine c diffs[2]!]
  expect (back == #[b.render, a.render, d.render]) "the diffs of arrays of 2000 items, or of tables of 2000 members"

end ProgramChecks

open ProgramChecks in
/-- Runs the checks of the program on the `exactjson` that its argument names; returns 1 when one fails. -/
def main (args : List String) : IO UInt32 := do
  let [exe] := args | do
    IO.eprintln "usage: lean --run Tests/Program.lean <exactjson>, as `lake test` does"
    return 2
  let checks : List (String × (String → IO Unit)) := [("parts numbered", partsNumbered),
    ("large inputs", largeInputs), ("framed at scale", framedAtScale), ("YAML collections", yamlCollections),
    ("YAML scalars", yamlScalars), ("YAML nesting", yamlNesting), ("YAML of JSON", yamlJson),
    ("TOML tables", tomlTables), ("TOML scalars", tomlScalars), ("TOML nesting", tomlNesting),
    ("TOML document", tomlDocument), ("RPC session", rpcSession), ("RPC interactive", rpcInteractive),
    ("random diffs", randomDiffs),
    ("random patches", randomPatches), ("large diffs", largeDiffs)]
  let mut failed := 0
  for (name, check) in checks do
    let start ← IO.monoMsNow
    try
      check exe
      IO.println s!"exactjson, {name}: passed in {(← IO.monoMsNow) - start} ms"
    catch e =>
      failed := failed + 1
      IO.eprintln s!"exactjson, {name}: failed: {e}"
  IO.println s!"{checks.length - failed} of {checks.length} checks of exactjson passed"
  return if failed == 0 then 0 else 1
