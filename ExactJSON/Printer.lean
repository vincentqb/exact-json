module

public import ExactJSON.Canonical
public import ExactJSON.DecimalText

@[expose] public section

namespace ExactJSON

def digitsExactly : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, r => digitsExactly k (r / 10) ++ [(r % 10).digitChar]

def TenPowers (ps : List (Nat × Nat)) : Prop := ∀ x ∈ ps, x.2 = 10 ^ x.1

def tenPowersTo (n e p : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  if _h : 1 < p ∧ 2 * p.log2 ≤ n.log2 ∧ p * p ≤ n then tenPowersTo n (2 * e) (p * p) ((e, p) :: ps)
  else (e, p) :: ps
termination_by n + 1 - p
decreasing_by
  have := Nat.lt_mul_self_iff.mpr _h.1
  have := _h.2.2
  omega

def lastDigits (k r : Nat) : String := ((10 ^ k + r % 10 ^ k).repr.drop 1).copy

def pushExactDigits (s : String) : List (Nat × Nat) → Nat → Nat → String
  | [], k, r => s ++ lastDigits k r
  | (e, p) :: rest, k, r =>
    if e < k then
      let q := r / p
      let r' := r - q * p
      pushExactDigits (pushExactDigits s rest (k - e) q) rest e r'
    else pushExactDigits s rest k r

def pushDigitsWith (s : String) : List (Nat × Nat) → Nat → String
  | ps, n =>
    if n < USize.size then (if s.isEmpty then n.repr else s ++ n.repr)
    else
      match ps with
      | [] => s ++ n.repr
      | (e, p) :: rest =>
        if p ≤ n then
          let q := n / p
          let r := n - q * p
          pushExactDigits (pushDigitsWith s rest q) rest e r
        else pushDigitsWith s rest n

def pushDigits (s : String) (n : Nat) : String :=
  if n < USize.size then (if s.isEmpty then n.repr else s ++ n.repr)
  else pushDigitsWith s (tenPowersTo n 16 (10 ^ 16) []) n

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

theorem tenPowersTo_powers (n e p : Nat) (ps : List (Nat × Nat)) (hp : p = 10 ^ e) (hps : TenPowers ps) :
    TenPowers (tenPowersTo n e p ps) := by
  fun_induction tenPowersTo n e p ps with
  | case1 e p ps h ih =>
    refine ih (by rw [hp, Nat.two_mul, Nat.pow_add]) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hps x hx
  | case2 e p ps h =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hps x hx

theorem lastDigits_toList (k r : Nat) : (lastDigits k r).toList = digitsExactly k r := by
  have h := toDigits_split k 1 (r % 10 ^ k) (by decide) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.one_mul, digitsExactly_mod] at h
  rw [lastDigits, String.toList_copy_drop, Nat.toList_repr, h, Nat.toDigits_of_lt_base (by decide)]
  rfl

private theorem sub_div_mul (r p : Nat) : r - r / p * p = r % p := by
  rw [Nat.mod_def, Nat.mul_comm]

private theorem pushExactDigits_toList (s : String) (ps : List (Nat × Nat)) (k r : Nat) :
    TenPowers ps → (pushExactDigits s ps k r).toList = s.toList ++ digitsExactly k r := by
  fun_induction pushExactDigits s ps k r with
  | case1 s k r =>
    intro _
    rw [String.toList_append, lastDigits_toList]
  | case2 s e p rest k r h q r' ih₂ ih₁ =>
    intro hps
    have hrest : TenPowers rest := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hp : p = 10 ^ e := hps (e, p) List.mem_cons_self
    rw [ih₁ hrest, ih₂ hrest, List.append_assoc]
    simp only [r', q]
    rw [sub_div_mul, hp, digitsExactly_mod, ← digitsExactly_add, Nat.sub_add_cancel (by omega)]
  | case3 s e p rest k r h ih =>
    intro hps
    exact ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))

theorem pushDigitsWith_toList (s : String) (ps : List (Nat × Nat)) (n : Nat) :
    TenPowers ps → (pushDigitsWith s ps n).toList = s.toList ++ Nat.toDigits 10 n := by
  fun_induction pushDigitsWith s ps n with
  | case1 ps n hn he =>
    intro _
    rw [String.isEmpty_iff.mp he, Nat.toList_repr]
    rfl
  | case2 ps n hn he =>
    intro _
    rw [String.toList_append, Nat.toList_repr]
  | case3 n hn =>
    intro _
    rw [String.toList_append, Nat.toList_repr]
  | case4 n hn e p rest h q r ih =>
    intro hps
    have hrest : TenPowers rest := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hp : p = 10 ^ e := hps (e, p) List.mem_cons_self
    have hq : 0 < n / 10 ^ e := Nat.div_pos (hp ▸ h) (Nat.pow_pos (by decide))
    rw [pushExactDigits_toList _ _ _ _ hrest, ih hrest, List.append_assoc]
    simp only [r, q]
    rw [sub_div_mul, hp, ← toDigits_split _ _ _ hq (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.mul_comm,
      Nat.div_add_mod]
  | case5 n hn e p rest h ih =>
    intro hps
    exact ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))

theorem pushDigits_toList (s : String) (n : Nat) : (pushDigits s n).toList = s.toList ++ Nat.toDigits 10 n := by
  rw [pushDigits]
  split
  · split
    · rename_i h
      rw [String.isEmpty_iff.mp h, Nat.toList_repr]
      rfl
    · rw [String.toList_append, Nat.toList_repr]
  · exact pushDigitsWith_toList s _ n (tenPowersTo_powers n 16 _ [] rfl (fun _ h => absurd h List.not_mem_nil))

theorem pushDigits_eq (s : String) (n : Nat) : pushDigits s n = s ++ n.repr :=
  String.toList_inj.mp (by rw [pushDigits_toList, String.toList_append, Nat.toList_repr])

def intText (n : Int) : String := if 0 ≤ n then pushDigits "" n.toNat else pushDigits "-" (-n).toNat

theorem intText_eq (n : Int) : intText n = toString n := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  unfold intText
  split
  · rw [pushDigits_eq, String.empty_append]
  · rw [pushDigits_eq]

def decimalText (d : Decimal) : String :=
  let ds := pushDigits "" d.digits
  let point : Int := ds.length + d.exponent
  let sign := if d.negative then "-" else ""
  let exponent := intText d.exponent
  let shifted := intText (point - 1)
  let plain : Int := max point 1 + 1 + max (-d.exponent) 1
  if plain ≤ ds.length + 1 + exponent.length ∧ plain ≤ ds.length + 2 + shifted.length then
    let padded := String.ofList (List.replicate (1 - point).toNat '0') ++ ds ++
      String.ofList (List.replicate (d.exponent + 1).toNat '0')
    sign ++ (padded.take (max point 1).toNat).copy ++ "." ++ (padded.drop (max point 1).toNat).copy
  else if exponent.length ≤ 1 + shifted.length then sign ++ ds ++ "e" ++ exponent
  else sign ++ (ds.take 1).copy ++ "." ++ (ds.drop 1).copy ++ "e" ++ shifted

@[simp] theorem decimalText_eq (d : Decimal) : decimalText d = d.text := by
  have hn : (pushDigits "" d.digits).length = d.digitChars.length := by
    rw [← String.length_toList, pushDigits_toList]
    rfl
  have hds : (pushDigits "" d.digits).toList = d.digitChars := by
    rw [pushDigits_toList]
    rfl
  apply String.toList_inj.mp
  unfold decimalText Decimal.text
  simp only [hn, intText_eq, String.toList_ofList]
  rw [d.scaled_length, d.scientific_length]
  have hsign : (if d.negative = true then "-" else "").toList = if d.negative = true then ['-'] else [] := by
    split <;> rfl
  by_cases h₁ : d.plainLength ≤ ↑(d.digitChars.length + 1 + (toString d.exponent).length) ∧
      d.plainLength ≤ ↑(d.digitChars.length + 2 + (toString (d.point - 1)).length)
  · rw [ite_eq_left h₁, ite_eq_left (by
      simp only [Decimal.plainLength, Decimal.point] at h₁
      omega)]
    simp only [String.toList_append, String.toList_copy_take, String.toList_copy_drop, String.toList_ofList, hsign,
      hds, Decimal.plain, Decimal.point, show ".".toList = ['.'] from rfl, List.append_assoc, List.cons_append,
      List.nil_append]
  · rw [ite_eq_right h₁, ite_eq_right (by
      simp only [Decimal.plainLength, Decimal.point] at h₁
      omega)]
    by_cases h₂ : d.digitChars.length + 1 + (toString d.exponent).length ≤
        d.digitChars.length + 2 + (toString (d.point - 1)).length
    · rw [ite_eq_left h₂, ite_eq_left (by
        simp only [Decimal.point] at h₂
        omega)]
      simp only [String.toList_append, hsign, hds, Decimal.scaled, Decimal.exponentChars,
        show "e".toList = ['e'] from rfl, List.append_assoc, List.cons_append, List.nil_append]
    · rw [ite_eq_right h₂, ite_eq_right (by
        simp only [Decimal.point] at h₂
        omega)]
      simp only [String.toList_append, String.toList_copy_take, String.toList_copy_drop, hsign, hds,
        Decimal.scientific, Decimal.exponentChars, Decimal.point, show ".".toList = ['.'] from rfl,
        show "e".toList = ['e'] from rfl, List.append_assoc, List.cons_append, List.nil_append]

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
