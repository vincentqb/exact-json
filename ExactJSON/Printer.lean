module

public import ExactJSON.Canonical

@[expose] public section

namespace ExactJSON

def digitsExactly : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, r => digitsExactly k (r / 10) ++ [(r % 10).digitChar]

/-- `s`, then the last `k` digits of `r` in base 10: the first half of them, then the second, down to pieces of at most
64. -/
def pushExactDigits (s : String) (k r : Nat) : String :=
  if k ≤ 64 then s ++ String.ofList (digitsExactly k r)
  else pushExactDigits (pushExactDigits s (k - k / 2) (r / 10 ^ (k / 2))) (k / 2) (r % 10 ^ (k / 2))
termination_by k
decreasing_by all_goals omega

/-- `s`, then the digits of `n` in base 10, written into the text in pieces of at most 64, with no list of them all. -/
def pushDigits (s : String) (n : Nat) : String :=
  if n < 10 ^ 64 then (if s.isEmpty then n.repr else s ++ n.repr)
  else pushExactDigits (pushDigits s (n / 10 ^ (n.log2 / 8))) (n.log2 / 8) (n % 10 ^ (n.log2 / 8))
termination_by n
decreasing_by
  have hlog : 212 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by decide))

private theorem digitsExactly_mod : ∀ (b r : Nat), digitsExactly b (r % 10 ^ b) = digitsExactly b r
  | 0, _ => rfl
  | b + 1, r => by
    simp only [digitsExactly]
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self, digitsExactly_mod b (r / 10),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 10 _)]

private theorem digitsExactly_add : ∀ (a b r : Nat), digitsExactly (a + b) r = digitsExactly a (r / 10 ^ b) ++ digitsExactly b r
  | a, 0, r => by simp [digitsExactly]
  | a, b + 1, r => by
    rw [← Nat.add_assoc]
    simp only [digitsExactly]
    rw [digitsExactly_add a b (r / 10), Nat.div_div_eq_div_mul, ← Nat.pow_succ', List.append_assoc]

private theorem pushExactDigits_toList : ∀ (s : String) (k r : Nat),
    (pushExactDigits s k r).toList = s.toList ++ digitsExactly k r := by
  intro s k
  induction k using Nat.strongRecOn generalizing s with
  | _ k ih =>
    intro r
    rw [pushExactDigits]
    split
    · rw [String.toList_append, String.toList_ofList]
    · rw [ih _ (by omega), ih _ (by omega), digitsExactly_mod, List.append_assoc]
      conv => rhs; rw [show k = (k - k / 2) + k / 2 by omega]
      rw [digitsExactly_add]

private theorem toDigits_split : ∀ (k q r : Nat), 0 < q → r < 10 ^ k →
    Nat.toDigits 10 (q * 10 ^ k + r) = Nat.toDigits 10 q ++ digitsExactly k r
  | 0, q, r, _, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [digitsExactly]
  | k + 1, q, r, hq, hr => by
    have hn : ¬ q * 10 ^ (k + 1) + r < 10 := by
      have : 10 ≤ q * 10 ^ (k + 1) := by
        calc 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (by omega) _
          _ ≤ q * 10 ^ (k + 1) := Nat.le_mul_of_pos_left _ hq
      omega
    rw [Nat.toDigits_eq_ite (by decide), ite_eq_right hn]
    have hdiv : (q * 10 ^ (k + 1) + r) / 10 = q * 10 ^ k + r / 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    have hmod : (q * 10 ^ (k + 1) + r) % 10 = r % 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    rw [hdiv, hmod, toDigits_split k q (r / 10) hq (by rw [Nat.pow_succ] at hr; omega)]
    simp only [digitsExactly, List.append_assoc]

theorem pushDigits_toList : ∀ (s : String) (n : Nat), (pushDigits s n).toList = s.toList ++ Nat.toDigits 10 n := by
  intro s n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [pushDigits]
    split
    · split
      · rename_i h
        rw [String.isEmpty_iff.mp h, Nat.toList_repr]
        rfl
      · rw [String.toList_append, Nat.toList_repr]
    · rename_i h
      have hlog : 212 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      have hp : 10 ^ (n.log2 / 8) ≤ n := by
        calc 10 ^ (n.log2 / 8) ≤ 16 ^ (n.log2 / 8) := Nat.pow_le_pow_left (by decide) _
          _ = 2 ^ (4 * (n.log2 / 8)) := by rw [Nat.pow_mul]
          _ ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ n := Nat.log2_self_le (by omega)
      have hq : 0 < n / 10 ^ (n.log2 / 8) := Nat.div_pos hp (Nat.pow_pos (by decide))
      rw [pushExactDigits_toList, ih _ (Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by decide))),
        List.append_assoc, ← toDigits_split _ _ _ hq (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.mul_comm,
        Nat.div_add_mod]

theorem pushDigits_eq (s : String) (n : Nat) : pushDigits s n = s ++ n.repr :=
  String.toList_inj.mp (by rw [pushDigits_toList, String.toList_append, Nat.toList_repr])

def intText (n : Int) : String := if 0 ≤ n then pushDigits "" n.toNat else pushDigits "-" (-n).toNat

theorem intText_eq (n : Int) : intText n = toString n := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  unfold intText
  split
  · rw [pushDigits_eq, String.empty_append]
  · rw [pushDigits_eq]

/-- `Decimal.text`, with the digits written into a text, not a list. -/
def decimalText (d : Decimal) : String :=
  let ds := pushDigits "" d.digits
  let point : Int := ds.length + d.exponent
  let orZero (t : String) : String := if t.isEmpty then "0" else t
  let sign := if d.negative then "-" else ""
  if 0 ≤ point ∧ d.exponent ≤ 0 then
    sign ++ orZero (ds.take point.toNat).copy ++ "." ++ orZero (ds.drop point.toNat).copy
  else sign ++ ds ++ "e" ++ intText d.exponent

@[simp] theorem decimalText_eq (d : Decimal) : decimalText d = d.text := by
  have hz : ∀ t : String, (if t.isEmpty then "0" else t).toList = if t.toList = [] then ['0'] else t.toList := by
    intro t
    by_cases h : t = ""
    · subst h
      rfl
    · rw [ite_eq_right (fun e => h (String.isEmpty_iff.mp e)),
        ite_eq_right (fun e => h (String.toList_eq_nil_iff.mp e))]
  apply String.toList_inj.mp
  unfold decimalText Decimal.text
  simp only [← String.length_toList, pushDigits_toList, String.toList_empty, List.nil_append]
  split
  · simp only [String.toList_append, hz, String.toList_copy_take, String.toList_copy_drop, pushDigits_toList,
      String.toList_empty, List.nil_append, String.toList_ofList]
    split <;> simp
  · simp only [String.toList_append, pushDigits_toList, String.toList_empty, List.nil_append, intText_eq,
      String.toList_ofList]
    split <;> simp

def floatOfFast? (m : Int) (q : Int) : Option Float :=
  let magnitude : Option Float :=
    if m = 0 then some 0.0
    else
      let n : Int := (pushDigits "" m.natAbs).length
      if n + q > 309 then none
      else if n + q < -324 then some 0.0
      else some (Float.ofScientific m.natAbs (q < 0) q.natAbs)
  match magnitude.map fun f => if m < 0 then -f else f with
  | some x => if finiteFloat x then some x else none
  | none => none

@[simp] theorem floatOfFast?_eq (m : Int) (q : Int) : floatOfFast? m q = floatOf? m q := by
  unfold floatOfFast? floatOf?
  simp only [← String.length_toList, pushDigits_toList, String.toList_empty, List.nil_append]
  rfl

end ExactJSON
