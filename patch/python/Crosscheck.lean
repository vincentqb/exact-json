import ExactJSONPatch

/-!
The cases of json-patch-tests, run by `python/crosscheck.py`: `lake env lean --run python/Crosscheck.lean CASES`.

CASES holds a case on each line, as the JSON array `[name, doc, patch, expected, error, disabled]`: the case's name,
the JSON texts of its document and its patch, the JSON text of the result it expects or null, the error it expects or
null, and whether it is disabled. For each case, a line `name<TAB>outcome<TAB>detail` is written, the outcome being

* `applied`, for a patch that applies, making what the case expects, or, when it expects neither a result nor an
  error, applying;
* `refused`, for a case that expects an error, which the JSON reader, the reader of a patch or the patch refuses;
* `skipped`, for a disabled case;
* `diverges`, for any other, with what happens.

And for each case with an expected result, a line `name<TAB>diff<TAB>holds` or `name<TAB>diff<TAB>fails`: whether the
diff of the document and the expected result, each way, is the canonical diff (`Value.diffSpec`) and patches each into
the other, and is empty for each and itself.
-/

open ExactJSON

/-- The value of the JSON text, or why the JSON reader refuses it. -/
def readJson (s : String) : Except String Value :=
  match (Value.reader 1000).run s.toUTF8 with
  | .ok v => .ok v
  | .error e => .error e.text

/-- What the patch makes of the document, or why it is refused. -/
def run (doc patch : String) : Except String Value := do
  let d ← (readJson doc).mapError (s!"the JSON reader refuses the document: {·}")
  let p ← (readJson patch).mapError (s!"the JSON reader refuses the patch: {·}")
  let ops ← (fromValue? p : Except String (Array Operation)).mapError (s!"the patch is refused: {·}")
  match d.patch ops with
  | some r => .ok r
  | none => .error "the patch fails"

/-- The outcome of a case, and its detail. -/
def outcome (doc patch : String) (expected error : Option String) : String × String :=
  match run doc patch, expected, error with
  | .error why, _, some _ => ("refused", why)
  | .error why, _, none => ("diverges", why)
  | .ok r, some e, _ =>
    match readJson e with
    | .ok e => if r == e then ("applied", r.render) else ("diverges", s!"makes {r.render}, not {e.render}")
    | .error why => ("diverges", s!"the JSON reader refuses the expected result: {why}")
  | .ok r, none, some _ => ("diverges", s!"makes {r.render}, where an error is expected")
  | .ok r, none, none => ("applied", r.render)

/-- Whether the diff of `a` and `b`, each way, is the canonical diff and patches each into the other, and is empty
for each and itself. -/
def diffHolds (a b : Value) : Bool :=
  a.diff b == a.diffSpec b && b.diff a == b.diffSpec a &&
    a.patch (a.diff b) == some b && b.patch (b.diff a) == some a && a.diff a == #[] && b.diff b == #[]

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lake env lean --run python/Crosscheck.lean CASES"; return 2
  for line in ← IO.FS.lines path do
    let .ok (.array #[.string name, .string doc, .string patch, expected, error, .boolean disabled]) := readJson line
      | IO.eprintln s!"not a case: {line}"; return 2
    let text : Value → Option String := fun | .string s => some s | _ => none
    let (kind, detail) := if disabled then ("skipped", "") else outcome doc patch (text expected) (text error)
    IO.println s!"{name}\t{kind}\t{detail}"
    if let some e := text expected then
      match readJson doc, readJson e with
      | .ok a, .ok b => IO.println s!"{name}\tdiff\t{if diffHolds a b then "holds" else "fails"}"
      | _, _ => IO.println s!"{name}\tdiff\tfails"
  return 0
