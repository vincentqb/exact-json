module

public import ExactJSONRPC.Demo
import ExactJSONRPC.Solution

open ExactJSON ExactJSON.RPC

def usage : String :=
  "usage: exactjson-rpc [--depth N] [--value] < requests.jsonl\n" ++
  "  answer each line of JSON-RPC 2.0 (a request, a notification or a batch) with a line, if any\n" ++
  "  with --value, answer the one message that standard input is\n" ++
  "  the methods are those of the specification's examples: subtract, sum, update, notify_hello and get_data,\n" ++
  "  each taking its arguments by name; texts nested deeper than N (by default 1000) are parse errors\n"

def serveStream (maxDepth : Nat) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let server := serveLines Demo.handle maxDepth
  let mut state := server.start
  let mut ended := true
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let (next, answers) := Id.run (server.feed state chunk)
    state := next
    ended := chunk[chunk.size - 1]! = 10
    for answer in answers do
      stdout.putStrLn answer
    stdout.flush
  if ended then return 0
  IO.eprintln "exactjson-rpc: the input ends inside a line, which goes unanswered"
  return 1

def serveValue (maxDepth : Nat) : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  if let some answer := Id.run (serve Demo.handle maxDepth bytes) then
    IO.println answer
  return 0

public def main (args : List String) : IO UInt32 := do
  let (maxDepth, flags) ← match args with
    | "--depth" :: n :: rest => match n.toNat? with
      | some d => pure (d, rest)
      | none => do IO.eprint usage; return 2
    | rest => pure (1000, rest)
  match flags with
  | [] => serveStream maxDepth
  | ["--value"] => serveValue maxDepth
  | _ =>
    IO.eprint usage
    return 2
