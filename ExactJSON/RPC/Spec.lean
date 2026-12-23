module

public import ExactJSON.Canonical
public import ExactJSON.Codec

@[expose] public section

namespace ExactJSON.RPC

inductive RequestId where
  | string (s : String)
  | integer (n : Int)
  | decimal (d : Decimal)
  | null
  deriving DecidableEq, Repr

def RequestId.value : RequestId → Value
  | .string s => .string s
  | .integer n => .integer n
  | .decimal d => .decimal d
  | .null => .null

def RequestId.of? : Value → Option RequestId
  | .string s => some (.string s)
  | .integer n => some (.integer n)
  | .decimal d => some (.decimal d)
  | .null => some .null
  | _ => none

structure Error where
  code : Int
  message : String
  data? : Option Value := none

def Error.value (e : Error) : Value :=
  .tableOf ([("code", .integer e.code)] ++ (match e.data? with | none => [] | some d => [("data", d)]) ++
    [("message", .string e.message)])

def response (id : RequestId) : Except Error Value → Value
  | .ok r => .tableOf [("id", id.value), ("jsonrpc", .string "2.0"), ("result", r)]
  | .error e => .tableOf [("error", e.value), ("id", id.value), ("jsonrpc", .string "2.0")]

def parseError (e : ReadError) : Error :=
  { code := -32700, message := "Parse error"
    data? := some (.tableOf [("message", .string e.message), ("offset", .integer e.offset)]) }

def invalidRequest : Error := { code := -32600, message := "Invalid Request" }

def methodNotFound : Error := { code := -32601, message := "Method not found" }

def invalidParams (why : String) : Error := { code := -32602, message := "Invalid params", data? := some (.string why) }

def params? : Option Value → Option Value
  | none => some (.table .nil)
  | some (.table ms) => some (.table ms)
  | some (.array xs) => some (.array xs)
  | some _ => none

def id? : Option Value → Option (Option RequestId)
  | none => some none
  | some v => (RequestId.of? v).map some

def request? (v : Value) : Option (Option RequestId × String × Value) :=
  match v.get? "jsonrpc", v.get? "method", params? (v.get? "params"), id? (v.get? "id") with
  | some (.string "2.0"), some (.string method), some params, some id => some (id, method, params)
  | _, _, _, _ => none

def request (id : RequestId) (method : String) (params : Value) : Value :=
  .tableOf [("id", id.value), ("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

def notification (method : String) (params : Value) : Value :=
  .tableOf [("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

def notification? (v : Value) : Option (String × Value) :=
  match request? v with
  | some (none, method, params) => some (method, params)
  | _ => none

def Error.of? (v : Value) : Option Error :=
  match v.get? "code", v.get? "message" with
  | some (.integer code), some (.string message) => some { code, message, data? := v.get? "data" }
  | _, _ => none

def response? (v : Value) : Option (RequestId × Except Error Value) :=
  match v.get? "jsonrpc", v.get? "method", (v.get? "id").bind RequestId.of?, v.get? "result", v.get? "error" with
  | some (.string "2.0"), none, some id, some result, none => some (id, .ok result)
  | some (.string "2.0"), none, some id, none, some error => (Error.of? error).map fun e => (id, .error e)
  | _, _, _, _, _ => none

inductive Message where
  | request (id : RequestId) (method : String) (params : Value)
  | notification (method : String) (params : Value)
  | response (id : RequestId) (outcome : Except Error Value)

def Message.value : Message → Value
  | .request id method params => RPC.request id method params
  | .notification method params => RPC.notification method params
  | .response id outcome => RPC.response id outcome

def Message.of? (v : Value) : Option Message :=
  match request? v with
  | some (some id, method, params) => some (.request id method params)
  | some (none, method, params) => some (.notification method params)
  | none => (response? v).map fun r => .response r.1 r.2

def Message.Valid : Message → Prop
  | .request _ _ params | .notification _ params => params? (some params) = some params
  | .response .. => True

def call {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (method : String) (params : Value) : m (Except Error Value) :=
  let c := Value.tableOf [(method, params)]
  match fromValue? (α := α) c with
  | .ok a => handle a
  | .error why => pure (.error (match FromValue.view (α := α) c with
    | .table .nil => methodNotFound
    | _ => invalidParams why))

def respondTo {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (v : Value) : m (Option Value) :=
  match request? v with
  | none => pure (some (response .null (.error invalidRequest)))
  | some (none, method, params) => (fun _ => none) <$> call handle method params
  | some (some id, method, params) => (fun r => some (response id r)) <$> call handle method params

def respond {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value)) :
    Except ReadError Value → m (Option Value)
  | .error e => pure (some (response .null (.error (parseError e))))
  | .ok (.array ⟨[]⟩) => pure (some (response .null (.error invalidRequest)))
  | .ok (.array ⟨items⟩) => (fun rs => match rs.filterMap id with
    | [] => none
    | out => some (.array out.toArray)) <$> items.mapM (respondTo handle)
  | .ok v => respondTo handle v

structure LineServer (m : Type → Type) where
  State : Type
  start : State
  feed : State → ByteArray → m (State × Array String)

def LineServer.run {m : Type → Type} [Monad m] (s : LineServer m) (chunks : List ByteArray) : m (Array String) :=
  (·.2) <$> chunks.foldlM (fun acc c => (fun r => (r.1, acc.2 ++ r.2)) <$> s.feed acc.1 c) (s.start, #[])

end ExactJSON.RPC

end
