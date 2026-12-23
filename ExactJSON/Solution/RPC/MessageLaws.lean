module

public import ExactJSON.RPC.Spec
public import ExactJSON.Solution.Lookup

public section

namespace ExactJSON.RPC

theorem RequestId.of?_value (id : RequestId) : RequestId.of? id.value = some id := by
  cases id <;> rfl

theorem Error.of?_value (e : Error) : Error.of? e.value = some e := by
  obtain ⟨code, message, data⟩ := e
  cases data <;> simp [Error.of?, Error.value, get?_tableOf, lookup_cons]

theorem request?_request (id : RequestId) (method : String) {params : Value}
    (h : params? (some params) = some params) :
    request? (request id method params) = some (some id, method, params) := by
  simp [request?, request, get?_tableOf, lookup_cons, h, id?, RequestId.of?_value]

theorem request?_notification (method : String) {params : Value} (h : params? (some params) = some params) :
    request? (notification method params) = some (none, method, params) := by
  simp [request?, notification, get?_tableOf, lookup_cons, h, id?]

theorem notification?_notification (method : String) {params : Value}
    (h : params? (some params) = some params) :
    notification? (notification method params) = some (method, params) := by
  rw [notification?, request?_notification method h]

theorem notification?_request (id : RequestId) (method : String) {params : Value}
    (h : params? (some params) = some params) : notification? (request id method params) = none := by
  rw [notification?, request?_request id method h]

theorem response?_response (id : RequestId) (outcome : Except Error Value) :
    response? (response id outcome) = some (id, outcome) := by
  cases outcome with
  | ok result => simp [response?, response, get?_tableOf, lookup_cons, RequestId.of?_value]
  | error e => simp [response?, response, get?_tableOf, lookup_cons, RequestId.of?_value, Error.of?_value]

theorem request?_response (id : RequestId) (outcome : Except Error Value) :
    request? (response id outcome) = none := by
  cases outcome <;> simp [request?, response, get?_tableOf, lookup_cons]

theorem response?_request (id : RequestId) (method : String) (params : Value) :
    response? (request id method params) = none := by
  simp [response?, request, get?_tableOf, lookup_cons]

theorem response?_notification (method : String) (params : Value) :
    response? (notification method params) = none := by
  simp [response?, notification, get?_tableOf, lookup_cons]

theorem response?_of_request? {v : Value} {r : Option RequestId × String × Value} (h : request? v = some r) :
    response? v = none := by
  cases hm : v.get? "method" with
  | none => simp [request?, hm] at h
  | some m => simp [response?, hm]

theorem request?_of_response? {v : Value} {r : RequestId × Except Error Value} (h : response? v = some r) :
    request? v = none := by
  cases hq : request? v with
  | none => rfl
  | some q => rw [response?_of_request? hq] at h; cases h

theorem Message.of?_request_iff {v : Value} {id : RequestId} {method : String} {params : Value} :
    Message.of? v = some (.request id method params) ↔ request? v = some (some id, method, params) := by
  unfold Message.of?
  cases hq : request? v with
  | none => cases response? v <;> simp
  | some q => obtain ⟨_ | i, m, p⟩ := q <;> simp

theorem Message.of?_notification_iff {v : Value} {method : String} {params : Value} :
    Message.of? v = some (.notification method params) ↔ request? v = some (none, method, params) := by
  unfold Message.of?
  cases hq : request? v with
  | none => cases response? v <;> simp
  | some q => obtain ⟨_ | i, m, p⟩ := q <;> simp

theorem Message.of?_response_iff {v : Value} {id : RequestId} {outcome : Except Error Value} :
    Message.of? v = some (.response id outcome) ↔ response? v = some (id, outcome) := by
  unfold Message.of?
  cases hq : request? v with
  | none => cases hr : response? v with
    | none => simp
    | some r => obtain ⟨i, o⟩ := r; simp
  | some q =>
    rw [response?_of_request? hq]
    obtain ⟨_ | i, m, p⟩ := q <;> simp

private def keys : List String := ["error", "id", "jsonrpc", "method", "params", "result"]

private theorem get?_keep (v : Value) {k : String} (hk : k ∈ keys) :
    (v.keepWith (keys.map fun k => (k, id))).get? k = v.get? k := by
  cases v with
  | table ms => rw [get?_keepWith, ite_eq_left hk]; rfl
  | _ => rfl

theorem Message.of?_keepWith (v : Value) :
    Message.of? (v.keepWith
        [("error", id), ("id", id), ("jsonrpc", id), ("method", id), ("params", id), ("result", id)]) =
      Message.of? v := by
  show Message.of? (v.keepWith (keys.map fun k => (k, id))) = _
  simp only [Message.of?, request?, response?, get?_keep v (k := "error") (by simp [keys]),
    get?_keep v (k := "id") (by simp [keys]), get?_keep v (k := "jsonrpc") (by simp [keys]),
    get?_keep v (k := "method") (by simp [keys]), get?_keep v (k := "params") (by simp [keys]),
    get?_keep v (k := "result") (by simp [keys])]

theorem Message.of?_value {m : Message} (h : m.Valid) : Message.of? m.value = some m := by
  cases m with
  | request id method params => simp [Message.of?, Message.value, request?_request id method h]
  | notification method params => simp [Message.of?, Message.value, request?_notification method h]
  | response id outcome => simp [Message.of?, Message.value, request?_response, response?_response]

theorem respondTo_request {m : Type → Type} [Monad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (id : RequestId) (method : String) {params : Value}
    (h : params? (some params) = some params) :
    respondTo handle (request id method params) = (fun r => some (response id r)) <$> call handle method params := by
  rw [respondTo, request?_request id method h]

theorem respondTo_notification {m : Type → Type} [Monad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (method : String) {params : Value}
    (h : params? (some params) = some params) :
    respondTo handle (notification method params) = (fun _ => none) <$> call handle method params := by
  rw [respondTo, request?_notification method h]

end ExactJSON.RPC
