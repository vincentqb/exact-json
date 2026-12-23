module

public import ExactJSON.RPC.Demo
public import ExactJSON.Solution
meta import ExactJSON.RPC.Demo
meta import ExactJSON.Solution

open ExactJSON ExactJSON.RPC ExactJSON.RPC.Demo

public section

def answerLines (chunks : List ByteArray) : Array String := Id.run ((serveLines handle 100).run chunks)

def answer (request : String) : Option String := (answerLines [(request ++ "\n").toUTF8])[0]?

def invalidRequestText : String := "{\"error\":{\"code\":-32600,\"message\":\"Invalid Request\"},\"id\":null,\"jsonrpc\":\"2.0\"}"

def parseErrorText (offset : Nat) (why : String) : String :=
  "{\"error\":{\"code\":-32700,\"data\":{\"message\":\"" ++ why ++ "\",\"offset\":" ++ toString offset ++
    "},\"message\":\"Parse error\"},\"id\":null,\"jsonrpc\":\"2.0\"}"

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

def valueOf (text : String) : Option Value := ((Value.reader 100).run text.toUTF8).toOption

def responseShown : Option (RequestId × Except Error Value) → String
  | none => "none"
  | some (id, .ok result) => s!"{id.value.render} ok {result.render}"
  | some (id, .error e) => s!"{id.value.render} error {e.value.render}"

def responseOf (text : String) : String := responseShown ((valueOf text).bind response?)

def kindOf (text : String) : String :=
  match (valueOf text).bind Message.of? with
  | some (.request ..) => "request"
  | some (.notification ..) => "notification"
  | some (.response ..) => "response"
  | none => "none"

def subtraction : Value := .tableOf [("minuend", .integer 42), ("subtrahend", .integer 23)]

#guard (request (.integer 3) "subtract" subtraction).render ==
  "{\"id\":3,\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":{\"minuend\":42,\"subtrahend\":23}}"
#guard (request (.string "a") "get_data" (.table .nil)).render ==
  "{\"id\":\"a\",\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"params\":{}}"
#guard (notification "update" (.tableOf [("values", .array #[.integer 1])])).render ==
  "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":{\"values\":[1]}}"

#guard responseOf "{\"jsonrpc\": \"2.0\", \"result\": 19, \"id\": 3}" == "3 ok 19"
#guard responseOf "{\"id\":\"a\",\"jsonrpc\":\"2.0\",\"result\":null,\"extra\":true}" == "\"a\" ok null"
#guard responseOf "{\"error\":{\"code\":-32601,\"message\":\"Method not found\"},\"id\":\"1\",\"jsonrpc\":\"2.0\"}" ==
  "\"1\" error {\"code\":-32601,\"message\":\"Method not found\"}"
#guard responseOf "{\"error\":{\"code\":-32602,\"data\":[1],\"message\":\"Invalid params\",\"more\":0},\"id\":null,\
    \"jsonrpc\":\"2.0\"}" == "null error {\"code\":-32602,\"data\":[1],\"message\":\"Invalid params\"}"
#guard responseOf "{\"error\":{\"code\":1,\"message\":\"m\"},\"id\":1,\"jsonrpc\":\"2.0\",\"result\":2}" == "none"
#guard responseOf "{\"id\":1,\"jsonrpc\":\"2.0\"}" == "none"
#guard responseOf "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"m\",\"result\":2}" == "none"
#guard responseOf "{\"id\":1,\"jsonrpc\":\"1.0\",\"result\":2}" == "none"
#guard responseOf "{\"id\":[1],\"jsonrpc\":\"2.0\",\"result\":2}" == "none"
#guard responseOf "{\"jsonrpc\":\"2.0\",\"result\":2}" == "none"
#guard responseOf "{\"error\":{\"code\":1.5,\"message\":\"m\"},\"id\":1,\"jsonrpc\":\"2.0\"}" == "none"
#guard responseOf "{\"error\":{\"code\":1},\"id\":1,\"jsonrpc\":\"2.0\"}" == "none"
#guard responseOf "{\"error\":\"m\",\"id\":1,\"jsonrpc\":\"2.0\"}" == "none"
#guard responseOf "[]" == "none"

#guard kindOf "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":1}" == "request"
#guard kindOf "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":{\"values\":[]}}" == "notification"
#guard kindOf "{\"jsonrpc\":\"2.0\",\"result\":[],\"id\":1}" == "response"
#guard kindOf "{\"jsonrpc\":\"2.0\",\"method\":\"m\",\"result\":[],\"id\":1}" == "request"
#guard kindOf "{\"jsonrpc\":\"2.0\",\"method\":\"m\",\"params\":1,\"id\":1}" == "none"
#guard kindOf "{\"jsonrpc\":\"2.0\",\"id\":1}" == "none"
#guard kindOf "[1]" == "none"

#guard (valueOf "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":[1]}").bind notification? ==
  some ("update", .array #[.integer 1])
#guard ((valueOf "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"id\":1}").bind notification?).isNone

def asked (id : RequestId) (method : String) (params : Value) : String :=
  match answer (request id method params).render with
  | none => "no answer"
  | some line => responseOf line

#guard asked (.integer 7) "subtract" subtraction == "7 ok 19"
#guard asked (.string "é") "sum" (.tableOf [("values", .array #[.integer 1, .integer 2, .integer 4])]) == "\"é\" ok 7"
#guard asked .null "get_data" (.table .nil) == "null ok [\"hello\",5]"
#guard asked (.integer 8) "foobar" (.table .nil) == "8 error {\"code\":-32601,\"message\":\"Method not found\"}"
#guard answer (notification "update" (.tableOf [("values", .array #[])])).render == none

example : Message.of? (Message.request (.integer 1) "subtract" subtraction).value =
    some (.request (.integer 1) "subtract" subtraction) := Message.of?_value rfl
example (id : RequestId) (outcome : Except Error Value) : response? (response id outcome) = some (id, outcome) :=
  response?_response id outcome
example (id : RequestId) (params : Value) (h : params? (some params) = some params) :
    respondTo handle (request id "get_data" params) =
      (fun r => some (response id r)) <$> call handle "get_data" params :=
  respondTo_request handle id "get_data" h

def chunksOf (n : Nat) (b : ByteArray) : List ByteArray :=
  (List.range ((b.size + n - 1) / n)).map fun i => b.extract (i * n) ((i + 1) * n)

def session : ByteArray :=
  ("{\"jsonrpc\":\"2.0\",\"method\":\"subtract\",\"params\":{\"minuend\":42,\"subtrahend\":23},\"id\":1}\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"update\",\"params\":{\"values\":[1,2]}}\n" ++
    "[{\"jsonrpc\":\"2.0\",\"method\":\"sum\",\"params\":{\"values\":[1,2,4]},\"id\":\"é\"},{\"foo\":\"boo\"}]\n" ++
    "{\"jsonrpc\": \"2.0\", \"method\": \"foobar, \"params\": \"bar\", \"baz]\n" ++
    "\n" ++
    "{\"jsonrpc\":\"2.0\",\"method\":\"get_data\",\"id\":null}\n").toUTF8

def linesAnswerInAnyChunks : IO Unit := do
  let whole := answerLines [session]
  unless whole.size == 5 do throw (IO.userError s!"the session has 5 answers, not {whole.size}")
  for n in [1, 2, 3, 5, 8, 13, 64] do
    let chunked := answerLines (chunksOf n session)
    unless chunked == whole do throw (IO.userError s!"in chunks of {n} bytes, the session is answered {chunked}")

#eval linesAnswerInAnyChunks
