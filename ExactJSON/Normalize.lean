module

public import ExactJSON.Value

public section

namespace ExactJSON

namespace Decimal

private theorem strip_mul_pow (c : Nat) (hc : c % 10 ≠ 0) (j : Nat) (q : Int) :
    strip (c * 10 ^ j) (q - j) = (c, q) := by
  induction j generalizing q with
  | zero =>
    rw [strip_eq, ite_eq_right (by simp only [Nat.pow_zero, Nat.mul_one]; omega)]
    simp
  | succ j ih =>
    have hc0 : 0 < c := by omega
    have hpos : 0 < c * 10 ^ (j + 1) := Nat.mul_pos hc0 (Nat.pow_pos (by decide))
    have hmod : c * 10 ^ (j + 1) % 10 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ _
    rw [strip_eq, ite_eq_left ⟨hpos, hmod⟩]
    have hdiv : c * 10 ^ (j + 1) / 10 = c * 10 ^ j := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by decide)
    rw [hdiv, show q - ((j + 1 : Nat) : Int) + 1 = q - (j : Int) by omega]
    exact ih q

theorem eq_of_parts {d e : Decimal} (h1 : d.mantissa = e.mantissa) (h2 : d.exponent = e.exponent) : d = e := by
  cases d
  cases e
  simp_all

theorem digits_mod {d : Decimal} (hd : d.digits ≠ 0) : d.digits % 10 ≠ 0 := by
  have := d.normal
  unfold Normal at this
  unfold digits at hd ⊢
  rwa [ite_eq_right hd] at this

private theorem exponent_zero {d : Decimal} (hd : d.digits = 0) : d.exponent = 0 := by
  have := d.normal
  unfold Normal at this
  unfold digits at hd
  rwa [ite_eq_left hd] at this

theorem normal_of_mod {c : Nat} (hc : c % 10 ≠ 0) (q : Int) : Normal c q := by
  unfold Normal
  rw [ite_eq_right (by omega)]
  exact hc

/-- The sign and the digits of a decimal make its mantissa. -/
theorem signed_digits (d : Decimal) : (if d.negative then -(d.digits : Int) else d.digits) = d.mantissa := by
  unfold negative digits
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

private theorem normalize_mul_pow (c : Int) (hc : c.natAbs % 10 ≠ 0) (j : Nat) (q : Int) :
    normalize (c * 10 ^ j) (q - j) = ⟨c, q, normal_of_mod hc q⟩ := by
  have hc0 : c ≠ 0 := fun h => hc (by rw [h]; rfl)
  have hp : (0 : Int) < 10 ^ j := Int.pow_pos (by decide)
  have hs : strip (c * 10 ^ j).natAbs (q - j) = (c.natAbs, q) := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact strip_mul_pow _ hc j q
  unfold normalize
  rw [dite_eq_right (Int.mul_ne_zero hc0 (Int.ne_of_gt hp))]
  refine eq_of_parts ?_ (by dsimp only; rw [hs])
  dsimp only
  rw [hs]
  rcases Int.lt_or_gt_of_ne hc0 with h | h
  · rw [ite_eq_left (Int.mul_neg_of_neg_of_pos h hp)]
    omega
  · rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt (Int.mul_pos h hp)))]
    omega

theorem eq_zero {d : Decimal} (hd : d.digits = 0) : d = ⟨0, 0, by decide⟩ :=
  eq_of_parts (Int.natAbs_eq_zero.mp hd) (exponent_zero hd)

/-- A decimal is the normal form of its mantissa times any power of ten, with the power taken off its exponent. -/
theorem normalize_of_normal (d : Decimal) (j : Nat) : normalize (d.mantissa * 10 ^ j) (d.exponent - j) = d := by
  by_cases hd : d.digits = 0
  · rw [Int.natAbs_eq_zero.mp hd, Int.zero_mul, eq_zero hd]
    rfl
  · exact normalize_mul_pow _ (digits_mod hd) j d.exponent

/-- The decimal of a sign and digits that do not end in 0, times a power of ten, has that sign, those digits and that
exponent. -/
theorem normalize_signed (neg : Bool) {c : Nat} (hc : c % 10 ≠ 0) (q : Int) :
    (normalize (if neg then -(c : Int) else c) q).negative = neg ∧
      (normalize (if neg then -(c : Int) else c) q).digits = c ∧
      (normalize (if neg then -(c : Int) else c) q).exponent = q := by
  have habs : (if neg then -(c : Int) else c).natAbs = c := by cases neg <;> simp
  have h := normalize_of_normal ⟨if neg then -(c : Int) else c, q, by rw [habs]; exact normal_of_mod hc q⟩ 0
  rw [Int.pow_zero, Int.mul_one, Int.natCast_zero, Int.sub_zero] at h
  rw [h]
  refine ⟨?_, habs, rfl⟩
  cases neg <;> simp only [Decimal.negative, Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

end Decimal

end ExactJSON
