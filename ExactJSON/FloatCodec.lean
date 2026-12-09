module

public import ExactJSON.ShortestLaws
public import ExactJSON.FloatSpecial
public import ExactJSON.Codec
meta import ExactJSON.Kill

public section

namespace ExactJSON

open FloatText ShortestLaws

private theorem pure_eq_ok {α : Type} (a : α) : (pure a : Except String α) = .ok a := rfl

private theorem toValue_finiteFloat {x : FiniteFloat} {d : Decimal} (hs : shortest x.val = some d) :
    toValue x = .decimal d := by
  show Value.decimal ((shortest x.val).getD default) = _
  rw [hs]
  rfl

theorem FiniteFloat.ofFloat?_val (x : FiniteFloat) : FiniteFloat.ofFloat? x.val = some x := by
  unfold FiniteFloat.ofFloat?
  rw [dite_eq_left ⟨x.finite, x.notNegZero⟩]

private theorem val_of_ofFloat? {y : Float} {f : FiniteFloat} (h : FiniteFloat.ofFloat? y = some f) : f.val = y := by
  unfold FiniteFloat.ofFloat? at h
  split at h
  · cases h
    rfl
  · cases h

theorem codec_finiteFloat (x : FiniteFloat) :
    (∃ d : Decimal, toValue x = .decimal d ∧ d.IsShortest x.val) ∧ (∀ w : Value, fromValue? w = .ok x ↔ w = toValue x) ∧
      ∀ w : Value, FromValue.view (α := FiniteFloat) w = w := by
  have hx : finiteFloat x.val = true := (isFinite_eq_finiteFloat x.val) ▸ x.finite
  obtain ⟨D, hs⟩ := shortest_isSome x.val hx x.notNegZero
  refine ⟨⟨D, toValue_finiteFloat hs, shortest_isShortest x.val hx D hs⟩, fun w => ?_, fun _ => rfl⟩
  rw [toValue_finiteFloat hs]
  constructor
  · intro h
    cases w with
    | decimal d =>
      simp only [fromValue?] at h
      split at h
      · rename_i y hy
        split at h
        · rename_i f hf
          split at h
          · rename_i e he
            split at h
            · rename_i hed
              simp only [pure_eq_ok, Except.ok.injEq] at h
              subst h hed
              rw [val_of_ofFloat? hf, he] at hs
              cases hs
              rfl
            · cases h
          · cases h
        · cases h
      · cases h
    | _ => cases h
  · rintro rfl
    simp only [fromValue?, floatOfFast?_eq]
    rw [floatsReadBack x.val hx D hs]
    simp only [FiniteFloat.ofFloat?_val, hs, ite_true, pure_eq_ok]

theorem codec_finiteFloat_rejects_null : kill% codec_finiteFloat (instToValueFiniteFloat := ⟨fun _ => .null⟩) := by
  intro h
  obtain ⟨d, hd, -⟩ := (h default).1
  cases hd

theorem codec_finiteFloat_rejects_failure :
    kill% codec_finiteFloat (instFromValueFiniteFloat := ⟨fun _ => .error "", id⟩) := by
  intro h
  cases ((h default).2.1 _).mpr rfl

end ExactJSON
