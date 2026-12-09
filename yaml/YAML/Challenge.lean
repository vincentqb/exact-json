module

public import ExactYAML.Grammar
public import ExactJSON.Read
meta import SoftwareChallenge

public section

namespace ExactJSON.YAML

def read : Nat → ByteArray → Except ReadError Value := sorry

theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  sorry

theorem read_json (maxDepth : Nat) (b : ByteArray) (v : Value) (h : (Value.reader maxDepth).run b = .ok v) :
    read maxDepth b = .ok v := by
  sorry

theorem read_text_rejects_null : kill read_text (read := fun _ _ => .ok .null) := by
  sorry

theorem read_text_rejects_json : kill read_text (read := fun d b => (Value.reader d).run b) := by
  sorry

theorem read_json_rejects_failure : kill read_json (read := fun _ _ => .error ⟨0, ""⟩) := by
  sorry

end ExactJSON.YAML
