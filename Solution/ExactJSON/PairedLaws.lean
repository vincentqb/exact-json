module

public import ExactJSON.Rfc8259

/-!
The strings of a tree that holds a value pair: each JSON text of a value is a JSON text whose strings pair.
-/

public section

namespace ExactJSON

namespace Rfc8259

mutual

theorem Faithful.paired : ∀ {t : Tree} {v : Value}, Faithful t v → Paired t
  | _, _, .null => .null
  | _, _, .boolean b => .boolean b
  | _, _, .number v => .number v
  | _, _, .string h => .string (by simp [h])
  | _, _, .array h => .array (FaithfulItems.paired h)
  | _, _, .object h _ => .object (FaithfulFields.paired h)

theorem FaithfulItems.paired : ∀ {xs : List Tree} {vs : List Value}, FaithfulItems xs vs → PairedItems xs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Faithful.paired h) (FaithfulItems.paired hs)

theorem FaithfulFields.paired : ∀ {fs : List (List Nat × Tree)} {ms : List (String × Value)},
    FaithfulFields fs ms → PairedFields fs
  | _, _, .nil => .nil
  | _, _, .cons hd h hs => .cons (by simp [hd]) (Faithful.paired h) (FaithfulFields.paired hs)

end

/-- A JSON text of a value is one whose strings pair. -/
theorem Text.paired {cs : List Char} {v : Value} (h : Text cs v) : ∃ t, Plain cs t ∧ Paired t :=
  let ⟨t, hp, hf⟩ := h
  ⟨t, hp, hf.paired⟩

end Rfc8259

end ExactJSON
