module

public import ExactJSONRPC.Demo
import ExactJSONRPC.Solution

open ExactJSON ExactJSON.RPC

def usage : String :=
  "usage: exactjson-rpc < requests.jsonl\n" ++
  "  answer each line of JSON-RPC 2.0 (a request, a notification or a batch) with a line, if any\n" ++
  "  the methods are those of the specification's examples: subtract, sum, update, notify_hello and get_data,\n" ++
  "  each taking its arguments by name; texts nested deeper than 1000 are parse errors\n"

/-- Answers the JSON Lines of standard input as their bytes arrive, within depth 1000; returns 1 when the input
ends inside a line, which goes unanswered, and 0 otherwise. -/
def serveStream : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let server := serveLines Demo.handle 1000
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

public def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprint usage
    return 2
  serveStream
