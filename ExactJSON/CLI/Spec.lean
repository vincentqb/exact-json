module

public import ExactJSON.ReadSpec

@[expose] public section

namespace ExactJSON.CLI

/-- The depth within which `exactjson` reads values; a value nested deeper is refused. -/
def maxDepth : Nat := 1000

/-- How `exactjson` cuts its input into parts. -/
inductive Framing where
  /-- A JSON text sequence (RFC 7464), each element a part. -/
  | seq
  /-- JSON Lines, each line a part. -/
  | lines
  /-- One JSON text, the one part, which may span lines, as a pretty-printed text does. -/
  | text

/-- How `exactjson` reads the bytes `b`, with `read` reading one JSON text: as a JSON text sequence when the first byte
is a record separator (0x1E); as JSON Lines when there are no bytes, or when the bytes before the first line feed
read as a value; and otherwise as one JSON text. -/
def framing (read : ByteArray → Except ReadError Value) (b : ByteArray) : Framing :=
  if b.size = 0 then .lines
  else if b.data[0]? = some 30 then .seq
  else match b.data.toList.splitOn 10 with
    | first :: _ :: _ => if (read ⟨first.toArray⟩).isOk then .lines else .text
    | _ => .text

/-- What `exactjson` writes for the value `v` of a line, or of the one text, with `render` writing its text: that
text and a line feed. -/
def lineText (render : Value → String) (v : Value) : String := render v ++ "\n"

/-- What `exactjson` writes for the value `v` of an element of a JSON text sequence, with `render` writing its text:
a record separator, that text and a line feed. -/
def elementText (render : Value → String) (v : Value) : String := "\x1e" ++ render v ++ "\n"

/-- What `exactjson` writes for the bytes `b`, part by part, with `read` reading one JSON text and `render` writing
the text of a value: the text of each part's value, or why the part has no value. `exactjson` reads by `readSpec`
and writes by `write` (`normalizer_run`). -/
def output (read : ByteArray → Except ReadError Value) (render : Value → String) (b : ByteArray) :
    Array (Except (FrameError ReadError) String) :=
  match framing read b with
  | .seq => (readEachElement read b).map (·.map (elementText render))
  | .lines => (readEachLine read b).map (·.map (lineText render))
  | .text => #[((read b).mapError .refused).map (lineText render)]

end ExactJSON.CLI
