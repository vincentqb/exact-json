module

public import ExactJSON.ShortestLaws
public import ExactJSON.FloatSpecial
public import ExactJSON.Codec

public section

namespace ExactJSON

open FloatText ShortestLaws

private theorem pure_eq_ok {α : Type} (a : α) : (pure a : Except String α) = .ok a := rfl

private theorem toValue_finiteFloat {x : FiniteFloat} {d : Decimal} (hs : shortest x.val = some d) :
    toValue x = .decimal d := by
  show Value.decimal ((shortest x.val).getD default) = _
  rw [hs]
  rfl

theorem codec_finiteFloat (x : FiniteFloat) :
    (∃ d : Decimal, toValue x = .decimal d ∧ d.IsShortest x.val) ∧ ∀ w : Value, fromValue? w = .ok x ↔ w = toValue x := by
  have hx : finiteFloat x.val = true := (isFinite_eq_finiteFloat x.val) ▸ x.finite
  obtain ⟨D, hs⟩ := shortest_isSome x.val hx
  refine ⟨⟨D, toValue_finiteFloat hs, shortest_isShortest x.val hx D hs⟩, fun w => ?_⟩
  rw [toValue_finiteFloat hs]
  constructor
  · intro h
    cases w with
    | decimal d =>
      simp only [fromValue?] at h
      split at h
      · rename_i y hy
        split at h
        · rename_i hfin
          split at h
          · rename_i e he
            split at h
            · rename_i hed
              simp only [pure_eq_ok, Except.ok.injEq] at h
              subst h hed
              rw [hs] at he
              cases he
              rfl
            · cases h
          · cases h
        · cases h
      · cases h
    | _ => cases h
  · rintro rfl
    simp only [fromValue?]
    rw [floatsReadBack x.val hx D hs]
    simp only [x.finite, dite_true, hs, ite_true, pure_eq_ok]

theorem codec_finiteFloat_rejects_null :
    ¬ ∀ (x : FiniteFloat),
      (∃ d : Decimal, @toValue FiniteFloat ⟨fun _ => .null⟩ x = .decimal d ∧ d.IsShortest x.val) ∧
        ∀ w : Value, @fromValue? FiniteFloat ⟨fun _ => .error "", id⟩ w = .ok x ↔
          w = @toValue FiniteFloat ⟨fun _ => .null⟩ x := by
  intro h
  exact absurd (((h default).2 .null).mpr rfl) (fun e => by cases e)

end ExactJSON
