module

public import ExactJSON.Value

public section

namespace ExactJSON

private theorem keysIncreaseFrom_iff (k : String) (l : List String) :
    keysIncreaseFrom k l = true ↔ (k :: l).Pairwise (· < ·) := by
  induction l generalizing k with
  | nil => simp [keysIncreaseFrom]
  | cons x rest ih =>
    simp only [keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hx, hp⟩
      refine List.Pairwise.cons ?_ hp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact Std.lt_trans hx (List.rel_of_pairwise_cons hp hy)
    · intro h
      exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..), h.of_cons⟩

theorem keysIncrease_iff (l : List String) : keysIncrease l = true ↔ l.Pairwise (· < ·) := by
  cases l with
  | nil => simp [keysIncrease]
  | cons k rest => exact keysIncreaseFrom_iff k rest

theorem nodup_of_increase {l : List String} (h : keysIncrease l = true) : l.Nodup :=
  List.Pairwise.imp (R := (· < ·)) (fun {a b} (hab : a < b) (heq : a = b) => by subst heq; exact Std.lt_irrefl hab)
    ((keysIncrease_iff l).mp h)

theorem itemsValid_iff (l : List Value) : itemsValid l = true ↔ ∀ v ∈ l, v.Valid := by
  induction l with
  | nil => simp [itemsValid]
  | cons v rest ih => simp [itemsValid, ih]

theorem membersValid_iff (l : List (String × Value)) : membersValid l = true ↔ ∀ m ∈ l, m.2.Valid := by
  induction l with
  | nil => simp [membersValid]
  | cons m rest ih => obtain ⟨k, v⟩ := m; simp [membersValid, ih]

end ExactJSON
