module

public import ExactJSON.Value

@[expose] public section

namespace ExactJSON

namespace Value

mutual

def beq : Value → Value → Bool
  | .null, .null => true
  | .string a, .string b => a == b
  | .integer a, .integer b => a == b
  | .decimal a, .decimal b => a == b
  | .boolean a, .boolean b => a == b
  | .array ⟨as⟩, .array ⟨bs⟩ => beqItems as bs
  | .table as, .table bs => beqMembers as bs
  | _, _ => false

def beqItems : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqItems as bs
  | _, _ => false

def beqMembers {lo lo' : Option String} : Members lo → Members lo' → Bool
  | .nil, .nil => true
  | .cons k _ a as, .cons l _ b bs => k == l && beq a b && beqMembers as bs
  | _, _ => false

end

mutual

private theorem eq_of_beq : (a b : Value) → Value.beq a b = true → a = b
  | .null, b, h => by cases b <;> simp_all [Value.beq]
  | .string x, b, h => by cases b <;> simp_all [Value.beq]
  | .integer x, b, h => by cases b <;> simp_all [Value.beq]
  | .decimal x, b, h => by cases b <;> simp_all [Value.beq]
  | .boolean x, b, h => by cases b <;> simp_all [Value.beq]
  | .array ⟨xs⟩, b, h => by
    rcases b with _ | _ | _ | _ | _ | ⟨⟨ys⟩⟩ | _ <;> simp [Value.beq] at h
    rw [eq_of_beqItems xs ys h]
  | .table xs, b, h => by
    rcases b with _ | _ | _ | _ | _ | _ | ys <;> simp [Value.beq] at h
    rw [eq_of_beqMembers xs ys h]

private theorem eq_of_beqItems : (xs ys : List Value) → Value.beqItems xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Value.beqItems]
  | _ :: _, [], h => by simp [Value.beqItems] at h
  | x :: xs, y :: ys, h => by
    simp only [Value.beqItems, Bool.and_eq_true] at h
    rw [eq_of_beq x y h.1, eq_of_beqItems xs ys h.2]

private theorem eq_of_beqMembers {lo : Option String} : (xs ys : Members lo) → Value.beqMembers xs ys = true → xs = ys
  | .nil, ys, h => by cases ys <;> simp_all [Value.beqMembers]
  | .cons .., .nil, h => by simp [Value.beqMembers] at h
  | .cons k _ x xs, .cons l _ y ys, h => by
    simp only [Value.beqMembers, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hxy⟩, hr⟩ := h
    rw [eq_of_beq x y hxy, eq_of_beqMembers xs ys hr]

end

mutual

private theorem beq_self : (a : Value) → Value.beq a a = true
  | .null => rfl
  | .string _ => by simp [Value.beq]
  | .integer _ => by simp [Value.beq]
  | .decimal _ => by simp [Value.beq]
  | .boolean _ => by simp [Value.beq]
  | .array ⟨xs⟩ => by
    simp only [Value.beq]
    exact beqItems_self xs
  | .table xs => by
    simp only [Value.beq]
    exact beqMembers_self xs

private theorem beqItems_self : (xs : List Value) → Value.beqItems xs xs = true
  | [] => rfl
  | x :: xs => by
    simp only [Value.beqItems, Bool.and_eq_true]
    exact ⟨beq_self x, beqItems_self xs⟩

private theorem beqMembers_self {lo : Option String} : (xs : Members lo) → Value.beqMembers xs xs = true
  | .nil => rfl
  | .cons _ _ x xs => by
    simp only [Value.beqMembers, Bool.and_eq_true, beq_self_eq_true, true_and]
    exact ⟨beq_self x, beqMembers_self xs⟩

end

theorem beq_eq_true_iff (a b : Value) : Value.beq a b = true ↔ a = b :=
  ⟨eq_of_beq a b, fun h => h ▸ beq_self a⟩

end Value

instance Value.instDecidableEq : DecidableEq Value := fun a b => decidable_of_iff _ (Value.beq_eq_true_iff a b)

end ExactJSON
