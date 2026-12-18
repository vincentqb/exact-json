module

public import ExactJSON.Solution.Patch.Pointer
public import ExactJSON.Codec
public import ExactJSON.Solution.Render

@[expose] public section

namespace ExactJSON

namespace Operation

def pointerAt (w : Value) (key : String) : Except String Pointer :=
  match w.get? key with
  | some (.string s) =>
    match Pointer.parse? s with
    | some p => .ok p
    | none => .error s!"{key}: expected a JSON Pointer, found string {(Value.string s).render}, {Pointer.refusal s}"
  | some v => withContext key (typeMismatch "a JSON Pointer" v)
  | none => .error s!"missing key \"{key}\""

def valueAt (w : Value) (key : String) : Except String Value :=
  match w.get? key with
  | some v => .ok v
  | none => .error s!"missing key \"{key}\""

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

instance instFromValueOperation : FromValue Operation where
  fromValue? := Operation.read
  view := Operation.view

end ExactJSON
