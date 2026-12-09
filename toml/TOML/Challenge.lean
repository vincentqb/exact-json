module

public import ExactTOML.Grammar
public import ExactJSON.Read
meta import SoftwareChallenge

public section

namespace ExactJSON.TOML

def read : Nat → ByteArray → Except ReadError Value := sorry

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

theorem read_text_rejects_empty : kill read_text (read := fun _ _ => .ok (.table #[])) := by
  sorry

theorem read_text_rejects_json : kill read_text (read := Value.read) := by
  sorry

end ExactJSON.TOML
