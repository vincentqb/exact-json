module

public import ExactJSON.Canonical

@[expose] public section

namespace ExactJSON

/-- How the scanner reads a text: any JSON text, or only a canonical one. Reading takes any JSON text; the
canonical mode is the scanner's own, and is to go. -/
inductive Spelling where
  | canonical
  | any
  deriving DecidableEq, Repr

def Spelling.Spells : Spelling → ByteArray → Value → Prop
  | .canonical, b, v => v.Valid ∧ b = (write v).toUTF8
  | .any, b, v => Holds b v

def Spelling.Begins (sp : Spelling) (maxDepth : Nat) (p : ByteArray) : Prop :=
  ∃ rest v, sp.Spells (p ++ rest) v ∧ v.depth ≤ maxDepth

end ExactJSON
