module

public import ExactJSON.Rfc8259Reader
public import ExactJSON.Canonical

public section

namespace ExactJSON

theorem toDigits_head?_ne_zero (m : Nat) (hm : 0 < m) : (Nat.toDigits 10 m).head? ≠ some '0' := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp only [List.head?_cons, ne_eq, Option.some.injEq, Nat.digitChar_eq_zero]
      omega
    · rw [List.head?_append]
      have high := ih (m / 10) (by omega) (by omega)
      cases h : (Nat.toDigits 10 (m / 10)).head? with
      | none => simp at h
      | some c =>
        simp only [h] at high ⊢
        exact high

theorem neighboursDistinct_of_pairwise : ∀ {l : List (String × Value)},
    l.Pairwise (fun a b => a.1 < b.1) → Rfc8259.neighboursDistinct l = true
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by
    simp only [Rfc8259.neighboursDistinct, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨Std.ne_of_lt (List.rel_of_pairwise_cons h List.mem_cons_self), neighboursDistinct_of_pairwise h.of_cons⟩

private theorem span_loop (p : Char → Bool) : ∀ (l acc token rest : List Char),
    List.span.loop p l acc = (token, rest) → acc.reverse ++ l = token ++ rest
  | [], acc, token, rest, h => by
    simp only [List.span.loop, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | a :: l, acc, token, rest, h => by
    simp only [List.span.loop] at h
    split at h
    · have := span_loop p l (a :: acc) token rest h
      simpa using this
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem span_append (p : Char → Bool) (l token rest : List Char) (h : l.span p = (token, rest)) :
    l = token ++ rest := by
  have := span_loop p l [] token rest h
  simpa using this

end ExactJSON
