module

public import ExactJSON.CLI.Spec
public import ExactJSON.RPC.Spec
public import ExactJSON.Patch.Spec

public section

namespace ExactJSON.CLI

/-- What `exactjson` runs: the parts of ExactJSON that read, write, answer and patch, which `Main` gives. -/
structure Parts where
  /-- Reads JSON by the framing rule, and gives the text of each part (`normalizer_run`). -/
  normalizer : FramedReader.{0} (FrameError ReadError) String
  /-- Reads one YAML text. -/
  yaml : ByteArray → Except ReadError Value
  /-- Reads one TOML text. -/
  toml : ByteArray → Except ReadError Value
  /-- Answers JSON-RPC 2.0 over JSON Lines. -/
  server : RPC.LineServer Id
  /-- Reads JSON Lines. -/
  lines : FramedReader.{0} (FrameError ReadError) Value
  /-- Writes the canonical text of a value. -/
  render : Value → String
  /-- Reads a JSON Patch. -/
  patch : Value → Except String (Array Operation)
  /-- The patch that makes one value another. -/
  diff : Value → Value → Array Operation

/-- The streams that `exactjson` reads and writes. -/
structure Streams where
  stdin : IO.FS.Stream
  stdout : IO.FS.Stream
  stderr : IO.FS.Stream

/-- What `exactjson` writes when it is given arguments that name no mode. -/
def usage : String :=
  "usage: exactjson [yaml | toml | rpc | patch] < input > output\n" ++
  "  exactjson: write the canonical text of each value that the input holds, and a line feed after each:\n" ++
  "    of each element of a JSON text sequence, after its record separator, when the input starts with one;\n" ++
  "    of each line of JSON Lines, when the bytes before the first line feed read as a value;\n" ++
  "    and otherwise of the one JSON text, which may span lines\n" ++
  "  exactjson yaml: write the canonical text of the value that the YAML text holds, and a line feed\n" ++
  "  exactjson toml: write the canonical text of the table that the TOML text holds, and a line feed\n" ++
  "  exactjson rpc: answer each line of JSON-RPC 2.0 (a request, a notification or a batch) with a line, if any,\n" ++
  "    as soon as its line feed arrives; the methods are those of the specification's examples: subtract, sum,\n" ++
  "    update, notify_hello and get_data, each taking its arguments by name\n" ++
  "  exactjson patch: for each line of JSON Lines, write the canonical text of the document that\n" ++
  "    {\"doc\": …, \"patch\": …} makes, or of the diff that {\"from\": …, \"to\": …} makes, and a line feed\n" ++
  "the exit status is 1 when exactjson or exactjson patch has a part of the input that has no output, which it\n" ++
  "  reports on standard error by its number; when exactjson yaml or exactjson toml refuses the text, which it\n" ++
  "  reports with why; and when the input of exactjson rpc ends inside a line, which goes unanswered; else 0.\n" ++
  "values nested deeper than 1000 are refused\n"

/-- Writes `parts` in turn, numbered on from `count`: each text to standard output, and why each part that has none
has none to standard error, after `name` and the part's number. The new count, and whether every part so far had a
text. -/
def emit (s : Streams) (name : String) (parts : Array (Except String String)) : Nat × Bool → IO (Nat × Bool)
  | (count, ok) => do
    let mut count := count
    let mut ok := ok
    for part in parts do
      count := count + 1
      match part with
      | .ok text => s.stdout.putStr text
      | .error why =>
        s.stderr.putStrLn s!"{name}: part {count}: {why}"
        ok := false
    return (count, ok)

/-- Reads standard input by `r` as its bytes arrive, 64 KiB at a time, and writes what `out` makes of each of its
outputs as soon as `r` yields it. Returns 1 if a part has no text, and 0 otherwise. -/
def stream {ε β : Type} (s : Streams) (name : String) (r : FramedReader.{0} ε β)
    (out : Except ε β → Except String String) : IO UInt32 := do
  let mut state := r.start
  let mut tally := (0, true)
  repeat
    let chunk ← s.stdin.read 65536
    if chunk.isEmpty then break
    let (next, parts) := r.feed state chunk
    state := next
    tally ← emit s name (parts.map out) tally
    s.stdout.flush
  tally ← emit s name ((r.finish state).toArray.map out) tally
  s.stdout.flush
  return if tally.2 then 0 else 1

/-- The bytes of standard input. -/
def readAll (s : Streams) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← s.stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

/-- Writes the canonical text of what `read` reads standard input as, and a line feed, and returns 0; or, when it
reads as nothing, writes why to standard error after `name`, and returns 1. -/
def convert (s : Streams) (name : String) (read : ByteArray → Except ReadError Value) (render : Value → String) :
    IO UInt32 := do
  match read (← readAll s) with
  | .ok v =>
    s.stdout.putStr (render v ++ "\n")
    s.stdout.flush
    return 0
  | .error e =>
    s.stderr.putStrLn s!"{name}: {e.text}"
    return 1

/-- The bytes of standard input through the next line feed, and at most 64 KiB, read a byte at a time: a read of
more bytes returns only once they have all arrived, so a client that waits for the answer to its line would wait
forever. No bytes at the end of the input. -/
def readLine (s : Streams) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let read ← s.stdin.read 1
    if read.isEmpty then break
    let byte := read.get! 0
    bytes := bytes.push byte
    if byte == 10 || bytes.size == 65536 then break
  return bytes

/-- Answers the JSON Lines of standard input, a line of text for each response, as soon as the line feed of the line
it answers arrives; returns 1 when the input ends inside a line, which goes unanswered, and 0 otherwise. -/
def serve (s : Streams) (server : RPC.LineServer Id) : IO UInt32 := do
  let mut state := server.start
  let mut ended := true
  repeat
    let chunk ← readLine s
    if chunk.isEmpty then break
    let (next, answers) := Id.run (server.feed state chunk)
    state := next
    ended := chunk[chunk.size - 1]! = 10
    for answer in answers do
      s.stdout.putStr (answer ++ "\n")
    s.stdout.flush
  if ended then return 0
  s.stderr.putStrLn "exactjson rpc: the input ends inside a line, which goes unanswered"
  return 1

/-- What `exactjson patch` makes of a line's value: for `{"doc": d, "patch": p}`, the document that the patch `p`
makes of `d`; for `{"from": a, "to": b}`, the patch that makes `a` into `b`; and otherwise why neither is made. -/
def patchLine (parts : Parts) : Value → Except String Value
  | .table ms => match ms.toList with
    | [("doc", d), ("patch", p)] => do
      let ops ← (parts.patch p).mapError (s!"patch: {·}")
      match d.patch ops with
      | some r => pure r
      | none => throw "the patch does not apply to the document"
    | [("from", a), ("to", b)] => pure (toValue (parts.diff a b))
    | _ => throw "the line holds neither {\"doc\": …, \"patch\": …} nor {\"from\": …, \"to\": …}"
  | v => throw s!"expected a table of doc and patch, or of from and to, found {v.shown}"

/-- `exactjson` with the arguments `args`, on the streams `s`; what it returns is its exit status. -/
def program (parts : Parts) (args : List String) (s : Streams) : IO UInt32 :=
  match args with
  | [] => stream s "exactjson" parts.normalizer fun o => o.mapError (·.text ReadError.text)
  | ["yaml"] => convert s "exactjson yaml" parts.yaml parts.render
  | ["toml"] => convert s "exactjson toml" parts.toml parts.render
  | ["rpc"] => serve s parts.server
  | ["patch"] => stream s "exactjson patch" parts.lines fun
    | .ok v => (patchLine parts v).map (parts.render · ++ "\n")
    | .error e => .error (e.text ReadError.text)
  | _ => do
    s.stderr.putStr usage
    return 2

end ExactJSON.CLI
