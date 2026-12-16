module

public import ExactJSON.RPC.Demo
public import Solution
meta import ExactJSON.RPC.Demo
meta import Solution

open ExactJSON ExactJSON.RPC ExactJSON.RPC.Demo

public section

/-- The answers to JSON Lines that arrive in the given chunks. -/
def answerLines (chunks : List ByteArray) : Array String := Id.run ((serveLines handle 100).run chunks)

/-- The answer to one message of one line, served as that line. -/
def answer (request : String) : Option String := (answerLines [(request ++ "\n").toUTF8])[0]?

def invalidRequestText : String := "{\"error\":{\"code\":-32600,\"message\":\"Invalid Request\"},\"id\":null,\"jsonrpc\":\"2.0\"}"

/-- The answer to a line that holds no value, refused at `offset` for the reason `why`. -/
def parseErrorText (offset : Nat) (why : String) : String :=
  "{\"error\":{\"code\":-32700,\"data\":{\"message\":\"" ++ why ++ "\",\"offset\":" ++ toString offset ++
    "},\"message\":\"Parse error\"},\"id\":null,\"jsonrpc\":\"2.0\"}"

-- The examples of JSON-RPC 2.0, §7, with each method's arguments by name.
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"subtract\", \"params\": {\"subtrahend\": 23, \"minuend\": 42}, \"id\": 3}" ==
  some "{\"id\":3,\"jsonrpc\":\"2.0\",\"result\":19}"
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"subtract\", \"params\": {\"minuend\": 42, \"subtrahend\": 23}, \"id\": 4}" ==
  some "{\"id\":4,\"jsonrpc\":\"2.0\",\"result\":19}"
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"update\", \"params\": {\"values\": [1,2,3,4,5]}}" == none
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"foobar\"}" == none
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"foobar\", \"id\": \"1\"}" ==
  some "{\"error\":{\"code\":-32601,\"message\":\"Method not found\"},\"id\":\"1\",\"jsonrpc\":\"2.0\"}"
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": \"foobar, \"params\": \"bar\", \"baz]" ==
  some ("{\"error\":{\"code\":-32700,\"data\":{\"message\":\"no JSON text goes on with this byte\",\"offset\":39},\
    \"message\":\"Parse error\"},\"id\":null,\"jsonrpc\":\"2.0\"}")
#guard answer "{\"jsonrpc\": \"2.0\", \"method\": 1, \"params\": \"bar\"}" == some invalidRequestText
-- JSON that holds no value is a parse error too: a name repeated, a surrogate unpaired, a value nested too deep.
#guard answer "{\"a\":1,\"a\":2}" == some (parseErrorText 9 "the table already has this name")
#guard answer "\"\\ud800\"" == some (parseErrorText 7 "the string holds an unpaired surrogate")
#guard answer (String.ofList (List.replicate 101 '[')) ==
  some (parseErrorText 100 "values nested deeper than 100 are refused")
#guard (answer "[{\"jsonrpc\": \"2.0\", \"method\": \"sum\", \"params\": {\"values\": [1,2,4]}, \"id\": \"1\"},\
    {\"jsonrpc\": \"2.0\", \"method\"]").any (·.startsWith "{\"error\":{\"code\":-32700,")
#guard answer "[]" == some invalidRequestText
#guard answer "[1]" == some s!"[{invalidRequestText}]"
#guard answer "[1,2,3]" == some s!"[{invalidRequestText},{invalidRequestText},{invalidRequestText}]"
#guard answer "[{\"jsonrpc\": \"2.0\", \"method\": \"sum\", \"params\": {\"values\": [1,2,4]}, \"id\": \"1\"},\
    {\"jsonrpc\": \"2.0\", \"method\": \"notify_hello\", \"params\": {\"value\": 7}},\
    {\"jsonrpc\": \"2.0\", \"method\": \"subtract\", \"params\": {\"minuend\": 42, \"subtrahend\": 23}, \"id\": \"2\"},\
    {\"foo\": \"boo\"},\
    {\"jsonrpc\": \"2.0\", \"method\": \"foo.get\", \"params\": {\"name\": \"myself\"}, \"id\": \"5\"},\
    {\"jsonrpc\": \"2.0\", \"method\": \"get_data\", \"id\": \"9\"}]" ==
  some ("[{\"id\":\"1\",\"jsonrpc\":\"2.0\",\"result\":7},{\"id\":\"2\",\"jsonrpc\":\"2.0\",\"result\":19}," ++
    invalidRequestText ++ ",{\"error\":{\"code\":-32601,\"message\":\"Method not found\"},\"id\":\"5\",\"jsonrpc\":\"2.0\"}," ++
    "{\"id\":\"9\",\"jsonrpc\":\"2.0\",\"result\":[\"hello\",5]}]")
#guard answer "[{\"jsonrpc\": \"2.0\", \"method\": \"notify_sum\", \"params\": {\"values\": [1,2,4]}},\
    {\"jsonrpc\": \"2.0\", \"method\": \"notify_hello\", \"params\": {\"value\": 7}}]" == none

-- What the transcript leaves open: arguments by position, wrong arguments, ids, and members the protocol lacks.
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":[42,23],\"id\":1}" ==
  some ("{\"error\":{\"code\":-32602,\"data\":\"subtract: expected a table (subtract), found an array\"," ++
    "\"message\":\"Invalid params\"},\"id\":1,\"jsonrpc\":\"2.0\"}")
#guard (answer "{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":{\"minuend\":\"x\",\"subtrahend\":1},\"id\":1}").any
  (·.startsWith "{\"error\":{\"code\":-32602,")
#guard (answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"params\":[1],\"id\":1}").any (·.startsWith "{\"error\":{\"code\":-32602,")
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":123456789012345678901234567890}" ==
  some "{\"id\":123456789012345678901234567890,\"jsonrpc\":\"2.0\",\"result\":[\"hello\",5]}"
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":null}" ==
  some "{\"id\":null,\"jsonrpc\":\"2.0\",\"result\":[\"hello\",5]}"
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":[1]}" == some invalidRequestText
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"params\":\"x\",\"id\":1}" == some invalidRequestText
#guard answer "{\"jsonrpc\":\"1.0\",\"method\":\"get_data\",\"id\":1}" == some invalidRequestText
#guard answer "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":1,\"extra\":true}" ==
  some "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":[\"hello\",5]}"
#guard answerLines ["{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":1}\n{\"jsonrpc\":\"2.0\",\"method\":\"upd".toUTF8,
    "ate\",\"params\":{\"values\":[]}}\n\n[]\n{\"id\":2".toUTF8] ==
  #["{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":[\"hello\",5]}",
    "{\"error\":{\"code\":-32700,\"data\":{\"message\":\"the text ends early\",\"offset\":0},\"message\":\"Parse error\"},\
      \"id\":null,\"jsonrpc\":\"2.0\"}", invalidRequestText]

/-- Cuts bytes into chunks of `n` bytes. -/
def chunksOf (n : Nat) (b : ByteArray) : List ByteArray :=
  (List.range ((b.size + n - 1) / n)).map fun i => b.extract (i * n) ((i + 1) * n)

/-- A session of every kind of line: requests, notifications, batches, a parse error and an empty line. -/
def session : ByteArray :=
  ("{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":{\"minuend\":42,\"subtrahend\":23},\"id\":1}\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":{\"values\":[1,2]}}\n" ++
    "[{\"jsonrpc\":\"2.0\",\"method\":\"sum\",\"params\":{\"values\":[1,2,4]},\"id\":\"é\"},{\"foo\":\"boo\"}]\n" ++
    "{\"jsonrpc\": \"2.0\", \"method\": \"foobar, \"params\": \"bar\", \"baz]\n" ++
    "\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":null}\n").toUTF8

/-- The line server answers a session the same however its bytes arrive, as `serveLines_run` proves. -/
def linesAnswerInAnyChunks : IO Unit := do
  let whole := answerLines [session]
  unless whole.size == 5 do throw (IO.userError s!"the session has 5 answers, not {whole.size}")
  for n in [1, 2, 3, 5, 8, 13, 64] do
    let chunked := answerLines (chunksOf n session)
    unless chunked == whole do throw (IO.userError s!"in chunks of {n} bytes, the session is answered {chunked}")

#eval linesAnswerInAnyChunks
