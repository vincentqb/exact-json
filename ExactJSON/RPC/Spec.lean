module

public import ExactJSON.Canonical
public import ExactJSON.Codec

@[expose] public section

namespace ExactJSON.RPC

/-- A request's identifier (JSON-RPC 2.0, §4): a string, a number, or null. A number keeps its exact value, so
the response carries the id the request gave, however many digits it has. -/
inductive RequestId where
  | string (s : String)
  | integer (n : Int)
  | decimal (d : Decimal)
  | null
  deriving DecidableEq, Repr

/-- The value of an id. -/
def RequestId.value : RequestId → Value
  | .string s => .string s
  | .integer n => .integer n
  | .decimal d => .decimal d
  | .null => .null

/-- The id that a value is: a string, a number, or null. -/
def RequestId.of? : Value → Option RequestId
  | .string s => some (.string s)
  | .integer n => some (.integer n)
  | .decimal d => some (.decimal d)
  | .null => some .null
  | _ => none

/-- An error object (§5.1): a code, a message, and data that the server may add. -/
structure Error where
  code : Int
  message : String
  data? : Option Value := none

/-- The value of an error object, without data when there is none. -/
def Error.value (e : Error) : Value :=
  .tableOf ([("code", .integer e.code)] ++ (match e.data? with | none => [] | some d => [("data", d)]) ++
    [("message", .string e.message)])

/-- The response object (§5) to the request whose id is `id`: its result, or its error. -/
def response (id : RequestId) : Except Error Value → Value
  | .ok r => .tableOf [("id", id.value), ("jsonrpc", .string "2.0"), ("result", r)]
  | .error e => .tableOf [("error", e.value), ("id", id.value), ("jsonrpc", .string "2.0")]

/-- §5.1, -32700: the text holds no value by `readSpec`: it is not JSON, or its JSON repeats a name in a table, leaves
a surrogate unpaired in a string, or nests deeper than the bound. The data says where reading stopped and why. -/
def parseError (e : ReadError) : Error :=
  { code := -32700, message := "Parse error"
    data? := some (.tableOf [("message", .string e.message), ("offset", .integer e.offset)]) }

/-- §5.1, -32600: the JSON is not a request object. -/
def invalidRequest : Error := { code := -32600, message := "Invalid Request" }

/-- §5.1, -32601: the server has no method of this name. -/
def methodNotFound : Error := { code := -32601, message := "Method not found" }

/-- §5.1, -32602: the method's parameters do not read. The data says why. -/
def invalidParams (why : String) : Error := { code := -32602, message := "Invalid params", data? := some (.string why) }

/-- The params of a request object (§4.2): a structured value, a table or an array, and `{}` when omitted. -/
def params? : Option Value → Option Value
  | none => some (.table .nil)
  | some (.table ms) => some (.table ms)
  | some (.array xs) => some (.array xs)
  | some _ => none

/-- The id of a request object (§4): none when omitted, as in a notification (§4.1), else a string, a number, or
null. -/
def id? : Option Value → Option (Option RequestId)
  | none => some none
  | some v => (RequestId.of? v).map some

/-- A request object (§4): a table whose `jsonrpc` is `"2.0"`, whose `method` is a string, whose `params`, if
present, is structured, and whose `id`, if present, is a string, a number, or null. Its other members are left
out. Gives its id, if any, its method, and its params. -/
def request? (v : Value) : Option (Option RequestId × String × Value) :=
  match v.get? "jsonrpc", v.get? "method", params? (v.get? "params"), id? (v.get? "id") with
  | some (.string "2.0"), some (.string method), some params, some id => some (id, method, params)
  | _, _, _, _ => none

/-- The call of `method` with `params` as the server's type of calls `α` reads it. A call is read from the table
of one member, the method, that holds the params: so ExactJSON writes a constructor of named arguments, which
makes each constructor of `α` a method whose parameters are by name (§4.2). A call that reads is handled. One that
does not is of an unknown method when `α` sees nothing of it (-32601), and else has invalid params (-32602). -/
def call {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (method : String) (params : Value) : m (Except Error Value) :=
  let c := Value.tableOf [(method, params)]
  match fromValue? (α := α) c with
  | .ok a => handle a
  | .error why => pure (.error (match FromValue.view (α := α) c with
    | .table .nil => methodNotFound
    | _ => invalidParams why))

/-- The response to one message (§4, §5): to a request object, the call's response, carrying the request's id;
to a notification, none, though it is called (§4.1); to anything else, an invalid request with id null. -/
def respondTo {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (v : Value) : m (Option Value) :=
  match request? v with
  | none => pure (some (response .null (.error invalidRequest)))
  | some (none, method, params) => (fun _ => none) <$> call handle method params
  | some (some id, method, params) => (fun r => some (response id r)) <$> call handle method params

/-- The response to what a text reads as (§5, §6). To a text that holds no value, a parse error with id null. To a
batch, an array of the responses to its members in order, or none when all of them are notifications, while an
empty array is an invalid request. To any other value, its response as one message. -/
def respond {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value)) :
    Except ReadError Value → m (Option Value)
  | .error e => pure (some (response .null (.error (parseError e))))
  | .ok (.array ⟨[]⟩) => pure (some (response .null (.error invalidRequest)))
  | .ok (.array ⟨items⟩) => (fun rs => match rs.filterMap id with
    | [] => none
    | out => some (.array out.toArray)) <$> items.mapM (respondTo handle)
  | .ok v => respondTo handle v

/-- A server of JSON Lines that reads its input as the bytes arrive: its state, its start, and its feed on a
chunk of bytes, which gives the next state and the responses it writes, each the text of one line. -/
structure LineServer (m : Type → Type) where
  State : Type
  start : State
  feed : State → ByteArray → m (State × Array String)

/-- The responses of a server fed the chunks in turn from its start. -/
def LineServer.run {m : Type → Type} [Monad m] (s : LineServer m) (chunks : List ByteArray) : m (Array String) :=
  (·.2) <$> chunks.foldlM (fun acc c => (fun r => (r.1, acc.2 ++ r.2)) <$> s.feed acc.1 c) (s.start, #[])

end ExactJSON.RPC

end
