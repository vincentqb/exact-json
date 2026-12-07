module

import ExactJSON
import ExactJSON.Solution
meta import ExactJSON

open ExactJSON

namespace StyleTests

def reads (α : Type) [FromValue α] (v : Value) : Bool := (fromValue? v : Except String α).isOk

def reencode (α : Type) [ToValue α] [FromValue α] (v : Value) : Option Value :=
  match (fromValue? v : Except String α) with
  | .ok a => some (toValue a)
  | .error _ => none

def text (v : Value) : String := v.render

inductive Event where
  | opened (path : String)
  | closed (path : String) (code : Nat)
  | ping

derive_json (internal "kind") Event

#guard text (toValue (Event.closed "/a" 3)) == "{\"code\":3,\"kind\":\"closed\",\"path\":\"/a\"}"
#guard text (toValue Event.ping) == "{\"kind\":\"ping\"}"
#guard reencode Event (toValue (Event.opened "/a")) == some (toValue (Event.opened "/a"))
#guard reencode Event (.table #[("kind", .string "opened"), ("path", .string "/a"), ("zz", .null)]) ==
  some (.table #[("kind", .string "opened"), ("path", .string "/a")])
#guard reencode Event (.table #[("code", .integer 1), ("kind", .string "ping")]) == some (toValue Event.ping)
#guard !reads Event (.table #[("opened", .table #[("path", .string "/a")])])
#guard !reads Event (.table #[("kind", .string "opened")])
#guard !reads Event (.table #[("kind", .string "shut"), ("path", .string "/a")])
#guard !reads Event (.table #[("kind", .string "ping"), ("kind", .string "ping")])
#guard !reads Event (.table #[("path", .string "/a"), ("kind", .string "opened")])
example (e : Event) : fromValue? (toValue e) = .ok e := LawfulValue.fromValue_toValue e

inductive Expr where
  | lit (value : Int)
  | add (lhs rhs : Expr)
  | many (items : Array Expr)

derive_json (internal "op") Expr

#guard text (toValue (Expr.add (.lit 1) (.many #[.lit 2]))) ==
  "{\"lhs\":{\"op\":\"lit\",\"value\":1},\"op\":\"add\",\"rhs\":{\"items\":[{\"op\":\"lit\",\"value\":2}],\"op\":\"many\"}}"
#guard reencode Expr (.table #[("lhs", .table #[("op", .string "lit"), ("value", .integer 1), ("x", .null)]),
  ("op", .string "add"), ("rhs", .table #[("op", .string "lit"), ("value", .integer 2)])]) ==
  some (toValue (Expr.add (.lit 1) (.lit 2)))
#guard !reads Expr (.table #[("op", .string "add"), ("lhs", .table #[("op", .string "lit")]),
  ("rhs", .table #[("op", .string "lit"), ("value", .integer 2)])])

inductive Call where
  | move (source target : String)
  | echo : String → Call
  | exit

derive_json (adjacent "method" "params") Call

#guard text (toValue (Call.move "a" "b")) == "{\"method\":\"move\",\"params\":{\"source\":\"a\",\"target\":\"b\"}}"
#guard text (toValue (Call.echo "hi")) == "{\"method\":\"echo\",\"params\":\"hi\"}"
#guard text (toValue Call.exit) == "{\"method\":\"exit\"}"
#guard reencode Call (.table #[("id", .integer 7), ("method", .string "move"),
  ("params", .table #[("source", .string "a"), ("target", .string "b"), ("z", .null)])]) ==
  some (toValue (Call.move "a" "b"))
#guard !reads Call (.table #[("move", .table #[("source", .string "a"), ("target", .string "b")])])
#guard !reads Call (.table #[("method", .string "move"), ("source", .string "a"), ("target", .string "b")])
#guard !reads Call (.table #[("method", .string "exit"), ("params", .null)])
#guard !reads Call (.table #[("params", .string "hi"), ("method", .string "echo")])

inductive Cmd where
  | seq : Array Cmd → Cmd
  | say (text : String) (next? : Option Cmd)
  | stop

derive_json (adjacent "type" "args") Cmd

#guard text (toValue (Cmd.seq #[.say "hi" (some .stop), .stop])) ==
  "{\"args\":[{\"args\":{\"next\":{\"type\":\"stop\"},\"text\":\"hi\"},\"type\":\"say\"},{\"type\":\"stop\"}],\"type\":\"seq\"}"
#guard reads Cmd (.table #[("args", .array #[]), ("id", .integer 1), ("type", .string "seq")])

inductive Ref where
  | name : String → Ref
  | number : Int → Ref

derive_json (untagged) Ref

#guard text (toValue (Ref.name "x")) == "\"x\""
#guard text (toValue (Ref.number 7)) == "7"
#guard reencode Ref (.integer 7) == some (.integer 7)
#guard !reads Ref (.table #[("name", .string "x")])
#guard !reads Ref (.boolean true)

inductive Outcome where
  | ok (result : Nat)
  | fail (error : String)

derive_json (untagged) Outcome

#guard text (toValue (Outcome.ok 1)) == "{\"result\":1}"
#guard text (toValue (Outcome.fail "bad")) == "{\"error\":\"bad\"}"
#guard reencode Outcome (.table #[("result", .integer 1), ("z", .null)]) == some (toValue (Outcome.ok 1))
#guard !reads Outcome (.table #[("ok", .table #[("result", .integer 1)])])
#guard !reads Outcome (.table #[("z", .null)])
#guard !reads Outcome (.table #[("error", .string "x"), ("result", .integer 1)])
#guard reads Outcome (.table #[("error", .string "x"), ("z", .integer 1)])

structure Fault where
  code : Int
  message : String

derive_json Fault

inductive Id where
  | text : String → Id
  | num : Int → Id

derive_json (untagged) Id

inductive Quantity where
  | whole : Int → Quantity
  | fraction : FiniteFloat → Quantity

derive_json (untagged) Quantity

#guard reads Quantity (.integer 21)
#guard reads Quantity (.decimal ⟨false, 215, -1, by decide⟩)
#guard !reads Quantity (.string "21")

inductive Request where
  | rename (path target : String)
  | ping

derive_json (adjacent "method" "params") Request

inductive Response where
  | success (result : String)
  | failure (error : Fault)

derive_json (untagged) Response

structure Envelope where
  jsonrpc : String
  id : Id

derive_json Envelope

def rpc (α : Type) [FromValue α] (s : String) : Except String α := (decode 64 s.toUTF8).mapError DecodeError.text

def request : String := "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"rename\",\"params\":{\"path\":\"a\",\"target\":\"b\"}}"

#guard match rpc Envelope request with
  | .ok e => e.jsonrpc == "2.0" && (match e.id with | .num 1 => true | _ => false)
  | .error _ => false
#guard match rpc Request request with
  | .ok (.rename "a" "b") => true
  | _ => false
#guard match rpc Envelope "{\"id\":\"x7\",\"jsonrpc\":\"2.0\",\"method\":\"ping\"}" with
  | .ok e => (match e.id with | .text "x7" => true | _ => false)
  | .error _ => false
#guard match rpc Response "{\"id\":1,\"jsonrpc\":\"2.0\",\"result\":\"done\"}" with
  | .ok (.success "done") => true
  | _ => false
#guard match rpc Response "{\"error\":{\"code\":-32601,\"message\":\"no such method\"},\"id\":1,\"jsonrpc\":\"2.0\"}" with
  | .ok (.failure f) => f.code == -32601 && f.message == "no such method"
  | _ => false
#guard !(rpc Response "{\"id\":1,\"jsonrpc\":\"2.0\"}").isOk
#guard text (toValue (Response.failure ⟨-32700, "parse error"⟩)) == "{\"error\":{\"code\":-32700,\"message\":\"parse error\"}}"

inductive Clash where
  | opened (path : String)

/--
error: constructor `StyleTests.Clash.opened` has an argument written under the key "path", which holds the
constructor's name
-/
#guard_msgs in
derive_json (internal "path") ToValue for Clash

inductive Positional where
  | pair : Nat → Nat → Positional

/--
error: constructor `StyleTests.Positional.pair` of an internally tagged type needs named arguments, or none
-/
#guard_msgs in
derive_json (internal "kind") ToValue for Positional

inductive Same where
  | a

/--
error: an adjacently tagged type needs two different keys, not "k" twice
-/
#guard_msgs in
derive_json (adjacent "k" "k") ToValue for Same

inductive Twin where
  | a : String → Twin
  | b : String → Twin

/--
error: constructors `StyleTests.Twin.a` and `StyleTests.Twin.b` both write strings, so an untagged value cannot
tell them apart
-/
#guard_msgs in
derive_json (untagged) ToValue for Twin

inductive Overlap where
  | a (x : Nat)
  | b (x : Nat) (y : Nat)

/--
error: every key that constructor `StyleTests.Overlap.a` always writes is one another table constructor writes too,
so an untagged value cannot be told to be one
-/
#guard_msgs in
derive_json (untagged) ToValue for Overlap

inductive Bare where
  | some : Nat → Bare
  | none

/--
error: constructor `StyleTests.Bare.none` of an untagged type needs arguments
-/
#guard_msgs in
derive_json (untagged) ToValue for Bare

inductive Tree where
  | leaf : Nat → Tree
  | node : Array Tree → Tree

/--
error: deriving ExactJSON instances for recursive untagged types is not supported
-/
#guard_msgs in
derive_json (untagged) ToValue for Tree

end StyleTests
