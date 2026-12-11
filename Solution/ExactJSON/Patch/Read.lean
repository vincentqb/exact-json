module

public import Solution.ExactJSON.Patch.Pointer
public import ExactJSON.Codec
public import Solution.ExactJSON.Render

/-!
How an operation of a JSON Patch is read from a value (RFC 6902, section 4): a table whose `op` member names one of
the six operations, whose `path` member, and `from` member for `move` and `copy`, are the texts of JSON Pointers, and
whose `value` member, for `add`, `replace` and `test`, is any value. The reader looks only at the members that
`Operation.view` keeps, so it ignores every other member, as section 4 asks, and when it refuses a value its message
says which member is missing or wrong, and why.
-/

@[expose] public section

namespace ExactJSON

namespace Operation

/-- The pointer whose text the table `w` holds at the key `key`, or why there is none. -/
def pointerAt (w : Value) (key : String) : Except String Pointer :=
  match w.get? key with
  | some (.string s) =>
    match Pointer.parse? s with
    | some p => .ok p
    | none => .error s!"{key}: expected a JSON Pointer, found string {(Value.string s).render}, {Pointer.refusal s}"
  | some v => withContext key (typeMismatch "a JSON Pointer" v)
  | none => .error s!"missing key \"{key}\""

/-- The value that the table `w` holds at the key `key`, or why there is none. -/
def valueAt (w : Value) (key : String) : Except String Value :=
  match w.get? key with
  | some v => .ok v
  | none => .error s!"missing key \"{key}\""

/-- The operation that the table `w` writes, as `Operation.toValue` writes it, whatever other members it has; or why
it writes none. -/
def read (w : Value) : Except String Operation :=
  match w with
  | .table _ =>
    match w.get? "op" with
    | some (.string "add") => return .add (← pointerAt w "path") (← valueAt w "value")
    | some (.string "remove") => return .remove (← pointerAt w "path")
    | some (.string "replace") => return .replace (← pointerAt w "path") (← valueAt w "value")
    | some (.string "move") => return .move (← pointerAt w "from") (← pointerAt w "path")
    | some (.string "copy") => return .copy (← pointerAt w "from") (← pointerAt w "path")
    | some (.string "test") => return .test (← pointerAt w "path") (← valueAt w "value")
    | some v => withContext "op" (typeMismatch "add, remove, replace, move, copy or test" v)
    | none => .error "missing key \"op\""
  | v => typeMismatch "a table (Operation)" v

end Operation

/-- An operation is read from what `Operation.view` keeps of a value. -/
instance instFromValueOperation : FromValue Operation where
  fromValue? := Operation.read
  view := Operation.view

end ExactJSON
