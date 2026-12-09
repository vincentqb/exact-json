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

theorem read_values (maxDepth : Nat) (v : Value) :
    (∃ b, read maxDepth b = .ok v) ↔ (∃ ms, v = .table ms) ∧ noNull v = true ∧ v.depth ≤ maxDepth := by
  sorry

theorem read_text_rejects_empty : kill read_text (read := fun _ _ => .ok (.table .nil)) := by
  sorry

theorem read_text_rejects_json : kill read_text (read := fun d b => (Value.reader d).run b) := by
  sorry

theorem read_values_rejects_empty : kill read_values (read := fun _ _ => .ok (.table .nil)) := by
  sorry

theorem read_values_rejects_json : kill read_values (read := fun d b => (Value.reader d).run b) := by
  sorry

end ExactJSON.TOML
