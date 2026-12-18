module

public import ExactJSON.CLI.Spec
public import ExactJSON.RPC.Spec
public import ExactJSON.Patch.Spec

public section

namespace ExactJSON.CLI

structure Parts where
  normalizer : FramedReader.{0} (FrameError ReadError) String
  yaml : ByteArray → Except ReadError Value
  toml : ByteArray → Except ReadError Value
  server : RPC.LineServer Id
  lines : FramedReader.{0} (FrameError ReadError) Value
  render : Value → String
  patch : Value → Except String (Array Operation)
  diff : Value → Value → Array Operation

structure Streams where
  stdin : IO.FS.Stream
  stdout : IO.FS.Stream
  stderr : IO.FS.Stream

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

def readAll (s : Streams) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← s.stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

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

def readLine (s : Streams) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let read ← s.stdin.read 1
    if read.isEmpty then break
    let byte := read.get! 0
    bytes := bytes.push byte
    if byte == 10 || bytes.size == 65536 then break
  return bytes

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
