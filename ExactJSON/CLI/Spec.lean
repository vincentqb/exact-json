module

public import ExactJSON.ReadSpec

@[expose] public section

namespace ExactJSON.CLI

def maxDepth : Nat := 1000

inductive Framing where
  | seq
  | lines
  | text

def framing (read : ByteArray → Except ReadError Value) (b : ByteArray) : Framing :=
  if b.size = 0 then .lines
  else if b.data[0]? = some 30 then .seq
  else match b.data.toList.splitOn 10 with
    | first :: _ :: _ => if (read ⟨first.toArray⟩).isOk then .lines else .text
    | _ => .text

def lineText (render : Value → String) (v : Value) : String := render v ++ "\n"

def elementText (render : Value → String) (v : Value) : String := "\x1e" ++ render v ++ "\n"

def output (read : ByteArray → Except ReadError Value) (render : Value → String) (b : ByteArray) :
    Array (Except (FrameError ReadError) String) :=
  match framing read b with
  | .seq => (readEachElement read b).map (·.map (elementText render))
  | .lines => (readEachLine read b).map (·.map (lineText render))
  | .text => #[((read b).mapError .refused).map (lineText render)]

end ExactJSON.CLI
