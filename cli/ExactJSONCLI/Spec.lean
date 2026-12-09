module

public import ExactJSON.Framing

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

/-- How `exactjson` reads the bytes `b`: as a JSON text sequence when the first byte is a record separator (0x1E);
as JSON Lines when there are no bytes, or when the bytes before the first line feed read as a value; and otherwise
as one JSON text. -/
def framing (b : ByteArray) : Framing :=
  if b.size = 0 then .lines
  else if b.data[0]? = some 30 then .seq
  else match b.data.toList.splitOn 10 with
    | first :: _ :: _ => if ((Value.reader maxDepth).run ⟨first.toArray⟩).isOk then .lines else .text
    | _ => .text

/-- What `exactjson` writes for the value `v` of a line, or of the one text: its canonical text and a line feed. -/
def lineText (v : Value) : String := v.render ++ "\n"

/-- What `exactjson` writes for the value `v` of an element of a JSON text sequence: a record separator, its
canonical text and a line feed. -/
def elementText (v : Value) : String := "\x1e" ++ v.render ++ "\n"

/-- What `exactjson` writes for the bytes `b`, part by part: the text of each part's value, or why the part has no
value. -/
def output (b : ByteArray) : Array (Except (FrameError ReadError) String) :=
  let read := (Value.reader maxDepth).run
  match framing b with
  | .seq => (readEachElement read b).map (·.map elementText)
  | .lines => (readEachLine read b).map (·.map lineText)
  | .text => #[((read b).mapError .refused).map lineText]

end ExactJSON.CLI
