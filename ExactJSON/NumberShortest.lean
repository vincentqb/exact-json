module

public import ExactJSON.DecimalText

public section

namespace ExactJSON

private theorem toDigits_length_pos (m : Nat) : 0 < (Nat.toDigits 10 m).length :=
  List.length_pos_iff.mpr Nat.toDigits_ne_nil

private theorem toDigits_lt (m : Nat) : m < 10 ^ (Nat.toDigits 10 m).length :=
  (Nat.length_toDigits_le_iff (by decide) (toDigits_length_pos m)).mp (Nat.le_refl _)

private theorem toDigits_length_mono {a b : Nat} (h : a ≤ b) :
    (Nat.toDigits 10 a).length ≤ (Nat.toDigits 10 b).length :=
  (Nat.length_toDigits_le_iff (by decide) (toDigits_length_pos b)).mpr (Nat.lt_of_le_of_lt h (toDigits_lt b))

private theorem toDigits_length_succ (a : Nat) :
    (Nat.toDigits 10 (a + 1)).length ≤ (Nat.toDigits 10 a).length + 1 := by
  refine (Nat.length_toDigits_le_iff (by decide) (by omega)).mpr ?_
  have := toDigits_lt a
  rw [Nat.pow_succ]
  omega

private theorem toDigits_length_small {a : Nat} (h : a < 10) : (Nat.toDigits 10 a).length = 1 := by
  rw [Nat.toDigits_of_lt_base h]
  rfl

private theorem toDigits_ge (m : Nat) (hm : m ≠ 0) : 10 ^ ((Nat.toDigits 10 m).length - 1) ≤ m := by
  generalize hn : (Nat.toDigits 10 m).length = n
  have hn1 : 0 < n := hn ▸ toDigits_length_pos m
  by_cases hn2 : n = 1
  · subst hn2
    exact Nat.pos_of_ne_zero hm
  · have := mt (Nat.length_toDigits_le_iff (b := 10) (n := m) (k := n - 1) (by decide) (by omega)).mpr (by omega)
    omega

private theorem int_length (s : Int) :
    (toString s).length = (if 0 ≤ s then 0 else 1) + (Nat.toDigits 10 s.natAbs).length := by
  rw [← String.length_toList, intToString_toList, List.length_append]
  split <;> rfl

private theorem int_length_pos (s : Int) : 0 < (toString s).length := by
  have := toDigits_length_pos s.natAbs
  rw [int_length]
  omega

private theorem int_length_succ_le (a : Int) : (toString (a + 1)).length ≤ (toString a).length + 1 := by
  rw [int_length, int_length]
  by_cases h : 0 ≤ a
  · have := toDigits_length_succ a.natAbs
    rw [show (a + 1).natAbs = a.natAbs + 1 by omega, ite_eq_left h, ite_eq_left (show 0 ≤ a + 1 by omega)]
    omega
  · have := toDigits_length_mono (show (a + 1).natAbs ≤ a.natAbs by omega)
    rw [ite_eq_right h]
    split <;> omega

private theorem int_length_le_succ (a : Int) : (toString a).length ≤ (toString (a + 1)).length + 1 := by
  rw [int_length, int_length]
  by_cases h : 0 ≤ a
  · have := toDigits_length_mono (show a.natAbs ≤ (a + 1).natAbs by omega)
    rw [ite_eq_left h, ite_eq_left (show 0 ≤ a + 1 by omega)]
    omega
  · rw [ite_eq_right h]
    by_cases h1 : a = -1
    · subst h1
      rw [show ((-1 : Int) + 1).natAbs = 0 from rfl, show (-1 : Int).natAbs = 1 from rfl,
        toDigits_length_small (show 0 < 10 by decide), toDigits_length_small (show 1 < 10 by decide)]
      decide
    · have := toDigits_length_succ (a + 1).natAbs
      rw [show a.natAbs = (a + 1).natAbs + 1 by omega, ite_eq_right (show ¬ 0 ≤ a + 1 by omega)]
      omega

private theorem int_length_add_le {a b : Int} {s : Nat} (h : a + s = b) :
    (toString b).length ≤ (toString a).length + s := by
  subst h
  induction s with
  | zero => simp
  | succ s ih =>
    have := int_length_succ_le (a + s)
    rw [show a + ((s + 1 : Nat) : Int) = a + s + 1 by omega]
    omega

private theorem int_length_le_add {a b : Int} {s : Nat} (h : a + s = b) :
    (toString a).length ≤ (toString b).length + s := by
  subst h
  induction s with
  | zero => simp
  | succ s ih =>
    have := int_length_le_succ (a + s)
    rw [show a + ((s + 1 : Nat) : Int) = a + s + 1 by omega]
    omega

private theorem int_length_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : (toString a).length ≤ (toString b).length := by
  have := toDigits_length_mono (show a.natAbs ≤ b.natAbs by omega)
  rw [int_length, int_length, ite_eq_left ha, ite_eq_left (show 0 ≤ b by omega)]
  omega

private theorem int_length_anti {a b : Int} (ha : a < 0) (h : b ≤ a) : (toString a).length ≤ (toString b).length := by
  have := toDigits_length_mono (show a.natAbs ≤ b.natAbs by omega)
  rw [int_length, int_length, ite_eq_right (show ¬ 0 ≤ a by omega), ite_eq_right (show ¬ 0 ≤ b by omega)]
  omega

private theorem nat_length (k : Nat) : (toString (k : Int)).length = (Nat.toDigits 10 k).length := by
  rw [int_length, ite_eq_left (show (0 : Int) ≤ (k : Int) by omega), show (k : Int).natAbs = k by omega, Nat.zero_add]

private theorem neg_length_le (k : Nat) : (toString (-(k : Int))).length ≤ 1 + (Nat.toDigits 10 k).length := by
  rw [int_length, show (-(k : Int)).natAbs = k by omega]
  split <;> omega

private theorem signed_length (neg : Bool) (m : Nat) :
    (toString (if neg then -(m : Int) else m)).length ≤
      (if neg then ['-'] else [] : List Char).length + (Nat.toDigits 10 m).length := by
  have h1 := nat_length m
  have h2 := neg_length_le m
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons] <;> omega

private theorem digit_bounds {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have low := UInt32.le_iff_toNat_le.mp h.1
  have high := UInt32.le_iff_toNat_le.mp h.2
  exact ⟨Nat.le_trans (by decide) low, Nat.le_trans high (by decide)⟩

private theorem zero_toNat : ('0' : Char).toNat = 48 := rfl

private theorem digitsValue_lt (ds : List Char) (h : ∀ c ∈ ds, c.isDigit = true) :
    Rfc8259.digitsValue ds < 10 ^ ds.length := by
  rw [Rfc8259.digitsValue_eq]
  induction ds with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c cs ih =>
    have hc := digit_bounds (h c List.mem_cons_self)
    have ih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero, List.length_cons, Nat.pow_succ, zero_toNat]
    have hmul : 10 ^ cs.length * (10 * 0 + (c.toNat - 48)) ≤ 10 ^ cs.length * 9 := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem digitsValue_ge {c : Char} (cs : List Char) (hc : c.isDigit = true) (h0 : c ≠ '0') :
    10 ^ cs.length ≤ Rfc8259.digitsValue (c :: cs) := by
  have hb := digit_bounds hc
  have h48 : c.toNat ≠ 48 := fun h => h0 (by rw [← Char.ofNat_toNat c, h])
  rw [Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero, zero_toNat]
  have hmul : 10 ^ cs.length * 1 ≤ 10 ^ cs.length * (10 * 0 + (c.toNat - 48)) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem digits_toDigits_length {ds : List Char} (hd : Rfc8259.Digits ds) :
    (Nat.toDigits 10 (Rfc8259.digitsValue ds)).length ≤ ds.length :=
  (Nat.length_toDigits_le_iff (by decide) (List.length_pos_iff.mpr hd.1)).mpr (digitsValue_lt ds hd.2)

private theorem strip_parts (m : Nat) : ∀ (q : Int), 0 < m →
    ∃ j : Nat, m = (Decimal.strip m q).1 * 10 ^ j ∧ (Decimal.strip m q).2 = q + j := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro q hm
    rw [Decimal.strip_eq]
    by_cases h : 0 < m ∧ m % 10 = 0
    · rw [ite_eq_left h]
      obtain ⟨j, h1, h2⟩ := ih (m / 10) (by omega) (q + 1) (by omega)
      refine ⟨j + 1, ?_, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, ← h1]
        omega
      · rw [h2]
        omega
    · rw [ite_eq_right h]
      exact ⟨0, by simp, by simp⟩

private theorem normalize_parts {m q : Int} {d : Decimal} (h : Decimal.normalize m q = d) (hm : m ≠ 0) :
    ∃ j : Nat, m.natAbs = d.digits * 10 ^ j ∧ q + j = d.exponent ∧ d.negative = decide (m < 0) := by
  subst h
  obtain ⟨j, h1, h2⟩ := strip_parts m.natAbs q (Int.natAbs_pos.mpr hm)
  have hpos : 0 < (Decimal.strip m.natAbs q).1 := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.zero_mul] at h1
    omega
  unfold Decimal.normalize
  rw [dite_eq_right hm]
  refine ⟨j, ?_, h2.symm, ?_⟩
  · have habs : (if m < 0 then -((Decimal.strip m.natAbs q).1 : Int) else ((Decimal.strip m.natAbs q).1 : Int)).natAbs =
        (Decimal.strip m.natAbs q).1 := by
      split <;> simp
    dsimp only [Decimal.digits]
    rw [habs]
    exact h1
  · have hsign : (if m < 0 then -((Decimal.strip m.natAbs q).1 : Int) else ((Decimal.strip m.natAbs q).1 : Int)) < 0 ↔
        m < 0 := by
      split <;> omega
    dsimp only [Decimal.negative]
    exact decide_eq_decide.mpr hsign

private theorem signed_parts (neg : Bool) {m : Nat} (hm : m ≠ 0) :
    (if neg then -(m : Int) else m) ≠ 0 ∧ (if neg then -(m : Int) else (m : Int)).natAbs = m ∧
      decide ((if neg then -(m : Int) else m) < 0) = neg := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega, decide_eq_false (by omega)⟩
  · simp only [↓reduceIte]
    exact ⟨by omega, by omega, decide_eq_true (by omega)⟩

private theorem pow_lt {a b x : Nat} (h1 : 10 ^ a ≤ x) (h2 : x < 10 ^ b) : a < b :=
  (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt h1 h2)

private theorem digit_facts {whole fd : List Char} (hw : Rfc8259.Whole whole) (hfd : ∀ c ∈ fd, c.isDigit = true)
    {D j : Nat} (hD : D ≠ 0) (hm : Rfc8259.digitsValue (whole ++ fd) = D * 10 ^ j) :
    (Nat.toDigits 10 D).length + j ≤ whole.length + fd.length ∧
      (whole.head? ≠ some '0' → whole.length + fd.length ≤ (Nat.toDigits 10 D).length + j) ∧
      (whole.head? = some '0' → whole.length = 1 ∧ (Nat.toDigits 10 D).length + j ≤ fd.length) := by
  have hpos := toDigits_length_pos D
  have hlow : 10 ^ ((Nat.toDigits 10 D).length - 1 + j) ≤ Rfc8259.digitsValue (whole ++ fd) := by
    rw [hm, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (toDigits_ge D hD)
  have hhigh : Rfc8259.digitsValue (whole ++ fd) < 10 ^ ((Nat.toDigits 10 D).length + j) := by
    rw [hm, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (toDigits_lt D) (Nat.pow_pos (by decide))
  refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
  · have hall : ∀ c ∈ whole ++ fd, c.isDigit = true := fun c hc =>
      (List.mem_append.mp hc).elim (hw.1.2 c) (hfd c)
    have := pow_lt hlow (digitsValue_lt _ hall)
    rw [List.length_append] at this
    omega
  · obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hw.1.1
    have hc : c ≠ '0' := fun hc => h0 (by subst hc; rfl)
    have := pow_lt (digitsValue_ge (w ++ fd) (hw.1.2 c List.mem_cons_self) hc) hhigh
    rw [List.length_append] at this
    simp only [List.length_cons]
    omega
  · have hwz := hw.2 h0
    subst hwz
    have hz : Rfc8259.digitsValue (['0'] ++ fd) = Rfc8259.digitsValue fd := digitsValue_zeros_append 1 fd
    rw [hz] at hlow
    have := pow_lt hlow (digitsValue_lt fd hfd)
    exact ⟨rfl, by omega⟩

private theorem value_facts {neg : Bool} {whole fd : List Char} {q : Int} {d : Decimal} (hw : Rfc8259.Whole whole)
    (hfd : ∀ c ∈ fd, c.isDigit = true)
    (hv : d = Decimal.normalize
      (if neg then -(Rfc8259.digitsValue (whole ++ fd) : Int) else Rfc8259.digitsValue (whole ++ fd)) q) :
    d.digits = 0 ∨ ∃ j : Nat, q + j = d.exponent ∧ d.negative = neg ∧
      d.digitChars.length + j ≤ whole.length + fd.length ∧
      (whole.head? ≠ some '0' → whole.length + fd.length ≤ d.digitChars.length + j) ∧
      (whole.head? = some '0' → whole.length = 1 ∧ d.digitChars.length + j ≤ fd.length) := by
  generalize hmv : Rfc8259.digitsValue (whole ++ fd) = m at hv
  by_cases hm : m = 0
  · left
    subst hm hv
    cases neg <;> rfl
  · right
    obtain ⟨hne, habs, hsign⟩ := signed_parts neg hm
    obtain ⟨j, h1, h2, h3⟩ := normalize_parts hv.symm hne
    rw [habs] at h1
    refine ⟨j, h2, h3.trans hsign, digit_facts hw hfd (fun h0 => hm ?_) (hmv.trans h1)⟩
    rw [h1, h0, Nat.zero_mul]

private theorem exponent_cases {e : List Char} {x : Option Int} (h : Rfc8259.Exponent e x) :
    (x = none ∧ e = []) ∨ ∃ (v : Int) (c : Char) (t : List Char),
      x = some v ∧ e = c :: t ∧ (c = 'e' ∨ c = 'E') ∧ (toString v).length ≤ t.length := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | plain hc hd =>
    refine .inr ⟨_, _, _, rfl, rfl, hc, ?_⟩
    rw [nat_length]
    exact digits_toDigits_length hd
  | plus hc hd =>
    refine .inr ⟨_, _, _, rfl, rfl, hc, ?_⟩
    have := digits_toDigits_length hd
    rw [nat_length, List.length_cons]
    omega
  | minus hc hd =>
    refine .inr ⟨_, _, _, rfl, rfl, hc, Nat.le_trans (neg_length_le _) ?_⟩
    have := digits_toDigits_length hd
    rw [List.length_cons]
    omega

private theorem plain_length (d : Decimal) : (d.plain.length : Int) = d.plainLength := by
  simp only [Decimal.plain, Decimal.plainLength, Decimal.point, List.length_append, List.length_cons,
    List.length_take, List.length_drop, List.length_replicate]
  omega

private theorem text_cases (d : Decimal) :
    (d.plainLength ≤ d.scaled.length ∧ d.plainLength ≤ d.scientific.length ∧
        d.text.toList = (if d.negative then ['-'] else []) ++ d.plain) ∨
      (¬(d.plainLength ≤ d.scaled.length ∧ d.plainLength ≤ d.scientific.length) ∧
        d.scaled.length ≤ d.scientific.length ∧ d.text.toList = (if d.negative then ['-'] else []) ++ d.scaled) ∨
      (¬(d.plainLength ≤ d.scaled.length ∧ d.plainLength ≤ d.scientific.length) ∧
        ¬d.scaled.length ≤ d.scientific.length ∧
        d.text.toList = (if d.negative then ['-'] else []) ++ d.scientific) := by
  rw [Decimal.text, String.toList_ofList]
  by_cases h1 : d.plainLength ≤ d.scaled.length ∧ d.plainLength ≤ d.scientific.length
  · exact .inl ⟨h1.1, h1.2, by rw [ite_eq_left h1]⟩
  · by_cases h2 : d.scaled.length ≤ d.scientific.length
    · exact .inr (.inl ⟨h1, h2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · exact .inr (.inr ⟨h1, h2, by rw [ite_eq_right h1, ite_eq_right h2]⟩)

private theorem text_length {d : Decimal} {body : List Char}
    (h : d.text.toList = (if d.negative then ['-'] else []) ++ body) :
    d.text.length = (if d.negative then ['-'] else [] : List Char).length + body.length := by
  rw [← String.length_toList, h, List.length_append]

private theorem text_bounds (d : Decimal) :
    (d.text.length : Int) ≤ (if d.negative then ['-'] else [] : List Char).length + d.plainLength ∧
      d.text.length ≤ (if d.negative then ['-'] else [] : List Char).length + d.scaled.length ∧
      d.text.length ≤ (if d.negative then ['-'] else [] : List Char).length + d.scientific.length := by
  have hp := plain_length d
  rcases text_cases d with ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩
  all_goals
    have hlen := text_length ht
    omega

private theorem zero_lengths {d : Decimal} (h : d.digits = 0) :
    (if d.negative then ['-'] else [] : List Char).length = 0 ∧ d.plainLength = 3 ∧ d.scaled.length = 3 := by
  have hn : d.digitChars.length = 1 := by
    rw [Decimal.digitChars, h]
    exact toDigits_length_small (by decide)
  have hd := Decimal.eq_zero h
  have he : d.exponent = 0 := by rw [hd]
  have hneg : d.negative = false := by
    rw [hd]
    rfl
  have hz : (toString (0 : Int)).length = 1 := (nat_length 0).trans (toDigits_length_small (by decide))
  refine ⟨?_, ?_, ?_⟩
  · rw [hneg]
    rfl
  · simp only [Decimal.plainLength, Decimal.point]
    omega
  · rw [d.scaled_length, he, hz]
    omega

private theorem sign_chars (b : Bool) : ∀ c ∈ (if b then ['-'] else [] : List Char), c = '-' := by
  cases b <;> simp

private theorem exponentChars_chars (x : Int) :
    ∀ c ∈ Decimal.exponentChars x, c.isDigit = true ∨ c = '-' ∨ c = 'e' := by
  intro c hc
  rw [Decimal.exponentChars, List.mem_cons, intToString_toList, List.mem_append] at hc
  rcases hc with rfl | hc | hc
  · exact .inr (.inr rfl)
  · split at hc
    · cases hc
    · exact .inr (.inl (List.mem_singleton.mp hc))
  · exact .inl (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem plain_chars (d : Decimal) : ∀ c ∈ d.plain, c.isDigit = true ∨ c = '.' := by
  intro c hc
  have hpad : ∀ c ∈ List.replicate (1 - d.point).toNat '0' ++ d.digitChars ++
      List.replicate (d.exponent + 1).toNat '0', c.isDigit = true := by
    intro c hc
    rw [List.mem_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · rw [List.eq_of_mem_replicate hc]
      rfl
    · exact d.digitChars_whole.1.2 c hc
    · rw [List.eq_of_mem_replicate hc]
      rfl
  simp only [Decimal.plain, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact .inl (hpad c (List.mem_of_mem_take hc))
  · exact .inr rfl
  · exact .inl (hpad c (List.mem_of_mem_drop hc))

private theorem scaled_chars (d : Decimal) : ∀ c ∈ d.scaled, c.isDigit = true ∨ c = '-' ∨ c = 'e' := by
  intro c hc
  rw [Decimal.scaled, List.mem_append] at hc
  rcases hc with hc | hc
  · exact .inl (d.digitChars_whole.1.2 c hc)
  · exact exponentChars_chars _ c hc

private theorem scientific_chars (d : Decimal) :
    ∀ c ∈ d.scientific, c.isDigit = true ∨ c = '-' ∨ c = '.' ∨ c = 'e' := by
  intro c hc
  rw [Decimal.scientific, List.mem_append, List.mem_cons, List.mem_append] at hc
  rcases hc with hc | rfl | hc | hc
  · exact .inl (d.digitChars_whole.1.2 c (List.mem_of_mem_take hc))
  · exact .inr (.inr (.inl rfl))
  · exact .inl (d.digitChars_whole.1.2 c (List.mem_of_mem_drop hc))
  · rcases exponentChars_chars _ c hc with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

private theorem exponent_not_mem_plain (d : Decimal) : 'e' ∉ (if d.negative then ['-'] else []) ++ d.plain := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact absurd (sign_chars _ _ h) (by decide)
  · rcases plain_chars d _ h with h | h <;> exact absurd h (by decide)

private theorem point_not_mem_scaled (d : Decimal) : '.' ∉ (if d.negative then ['-'] else []) ++ d.scaled := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact absurd (sign_chars _ _ h) (by decide)
  · rcases scaled_chars d _ h with h | h | h <;> exact absurd h (by decide)

private theorem text_lt_plain {d : Decimal} (h : 'e' ∈ d.text.toList) :
    (d.text.length : Int) < (if d.negative then ['-'] else [] : List Char).length + d.plainLength := by
  rcases text_cases d with ⟨-, -, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩
  · rw [ht] at h
    exact absurd h (exponent_not_mem_plain d)
  all_goals
    have hlen := text_length ht
    omega

private theorem text_lt_scaled {d : Decimal} (hp : '.' ∈ d.text.toList) (he : 'e' ∈ d.text.toList) :
    d.text.length < (if d.negative then ['-'] else [] : List Char).length + d.scaled.length := by
  rcases text_cases d with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, h2, ht⟩
  · rw [ht] at he
    exact absurd he (exponent_not_mem_plain d)
  · rw [ht] at hp
    exact absurd hp (point_not_mem_scaled d)
  · have hlen := text_length ht
    omega

private theorem exponent_mem {c : Char} (hc : c = 'e' ∨ c = 'E') {l t : List Char} (he : 'e' ∉ l ++ c :: t)
    (hE : 'E' ∉ l ++ c :: t) : False := by
  rcases hc with rfl | rfl
  · exact he (by simp)
  · exact hE (by simp)

private theorem decimal_lower {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d)) :
    d.text.length ≤ cs.length ∧
      ('e' ∉ cs → 'E' ∉ cs →
        ((if d.negative then ['-'] else [] : List Char).length : Int) + d.plainLength ≤ cs.length) ∧
      ('.' ∉ cs → (if d.negative then ['-'] else [] : List Char).length + d.scaled.length ≤ cs.length) := by
  obtain ⟨neg, whole, f, e, fraction, exponent, rfl, hw, hf, he, hv⟩ := h
  obtain ⟨hbp, hbs, hbc⟩ := text_bounds d
  have hW : 0 < whole.length := List.length_pos_iff.mpr hw.1.1
  have hsl := d.scaled_length
  have hcl := d.scientific_length
  have hpl : d.plainLength = max d.point 1 + 1 + max (-d.exponent) 1 := rfl
  have hpt : d.point = d.digitChars.length + d.exponent := rfl
  cases hf with
  | none =>
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, hc, ht⟩
    · simp [Rfc8259.numberOf] at hv
    · simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, Value.decimal.injEq] at hv
      simp only [List.length_append, List.length_cons]
      have hv1 := int_length_pos v
      have hnil : ([] : List Char).length = 0 := rfl
      rcases value_facts hw (fd := []) (by simp) hv with h0 | ⟨j, hq, rfl, f1, -, -⟩
      · obtain ⟨z1, z2, z3⟩ := zero_lengths h0
        exact ⟨by omega, fun _ _ => by omega, fun _ => by omega⟩
      · have h1 := int_length_add_le (a := v) (b := d.exponent) (s := j) (by omega)
        exact ⟨by omega, fun h2 h3 => (exponent_mem hc h2 h3).elim, fun _ => by omega⟩
  | @some fd hfd =>
    have hT : 0 < fd.length := List.length_pos_iff.mpr hfd.1
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, hc, ht⟩
    · simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, Value.decimal.injEq] at hv
      simp only [List.length_append, List.length_cons]
      rcases value_facts hw hfd.2 hv with h0 | ⟨j, hq, rfl, f1, -, -⟩
      · obtain ⟨z1, z2, z3⟩ := zero_lengths h0
        exact ⟨by omega, fun _ _ => by omega, fun h => absurd (by simp) h⟩
      · exact ⟨by omega, fun _ _ => by omega, fun h => absurd (by simp) h⟩
    · simp only [Rfc8259.numberOf, Option.getD_some, Value.decimal.injEq] at hv
      simp only [List.length_append, List.length_cons]
      have hv1 := int_length_pos v
      refine ⟨?_, fun h1 h2 => (exponent_mem hc h1 h2).elim, fun h => absurd (by simp) h⟩
      rcases value_facts hw hfd.2 hv with h0 | ⟨j, hq, rfl, f1, f2, f3⟩
      · obtain ⟨z1, z2, z3⟩ := zero_lengths h0
        omega
      · by_cases hh : whole.head? = some '0'
        · obtain ⟨hW1, f3⟩ := f3 hh
          have h1 := int_length_le_add (a := d.point - 1) (b := v)
            (s := fd.length - (d.digitChars.length + j) + 1) (by omega)
          omega
        · have f2 := f2 hh
          by_cases hE : 0 ≤ d.exponent
          · by_cases hj : j ≤ fd.length
            · have h1 := int_length_mono hE (show d.exponent ≤ v by omega)
              omega
            · have h1 := int_length_add_le (a := v) (b := d.exponent) (s := j - fd.length) (by omega)
              omega
          · by_cases hp : 1 ≤ d.point
            · omega
            · have h1 := int_length_anti (a := d.point - 1) (b := v) (by omega) (by omega)
              omega

private theorem takeWhile_all {p : Char → Bool} {l : List Char} (hl : ∀ c ∈ l, p c = true) : l.takeWhile p = l := by
  have h := List.takeWhile_append_of_pos (l₂ := []) hl
  simp only [List.append_nil, List.takeWhile_nil] at h
  exact h

private theorem takeWhile_stop {p : Char → Bool} {l : List Char} (hl : ∀ c ∈ l, p c = true) (c : Char)
    (hc : p c = false) (r : List Char) : (l ++ c :: r).takeWhile p = l := by
  rw [List.takeWhile_append_of_pos hl, List.takeWhile_cons_of_neg (Bool.eq_false_iff.mp hc), List.append_nil]

private theorem sign_holds {p : Char → Bool} (hp : p '-' = true) (b : Bool) :
    ∀ c ∈ (if b then ['-'] else [] : List Char), p c = true := fun c hc => by
  rw [sign_chars b c hc]
  exact hp

private theorem sign_count (b : Bool) : (if b then ['-'] else [] : List Char).countP Char.isDigit = 0 := by
  cases b <;> rfl

private theorem digits_count {ds : List Char} (h : ∀ c ∈ ds, c.isDigit = true) :
    ds.countP Char.isDigit = ds.length :=
  List.countP_eq_length.mpr h

private theorem digit_marks {c : Char} (h : c.isDigit = true) :
    (c != 'e') = true ∧ (c != 'E') = true ∧ (c != '.') = true := by
  refine ⟨bne_iff_ne.mpr ?_, bne_iff_ne.mpr ?_, bne_iff_ne.mpr ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

private theorem marker_stop {c : Char} (h : c = 'e' ∨ c = 'E') : (c != 'e' && c != 'E') = false := by
  rcases h with rfl | rfl <;> decide

private theorem digitChars_le {neg : Bool} {whole fd : List Char} {q : Int} {d : Decimal} (hw : Rfc8259.Whole whole)
    (hfd : ∀ c ∈ fd, c.isDigit = true)
    (hv : d = Decimal.normalize
      (if neg then -(Rfc8259.digitsValue (whole ++ fd) : Int) else Rfc8259.digitsValue (whole ++ fd)) q) :
    d.digitChars.length ≤ whole.length + fd.length := by
  rcases value_facts hw hfd hv with h0 | ⟨j, -, -, h1, -, -⟩
  · have hW : 0 < whole.length := List.length_pos_iff.mpr hw.1.1
    have h1 : d.digitChars.length = 1 := by
      rw [Decimal.digitChars, h0]
      exact toDigits_length_small (by decide)
    omega
  · omega

private theorem text_mantissa {d : Decimal} (he : 'e' ∈ d.text.toList) :
    (d.text.toList.takeWhile (· != 'e')).countP Char.isDigit = d.digitChars.length := by
  have hd : ∀ c ∈ d.digitChars, c.isDigit = true := d.digitChars_whole.1.2
  have hs : ∀ c ∈ (if d.negative then ['-'] else [] : List Char), (c != 'e') = true := sign_holds (by decide) _
  have hp : ∀ c : Char, c.isDigit = true → (c != 'e') = true := fun c hc => (digit_marks hc).1
  rcases text_cases d with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩
  · rw [ht] at he
    exact absurd he (exponent_not_mem_plain d)
  · have hl : ∀ c ∈ (if d.negative then ['-'] else []) ++ d.digitChars, (c != 'e') = true :=
      List.forall_mem_append.mpr ⟨hs, fun c hc => hp c (hd c hc)⟩
    rw [ht, Decimal.scaled, Decimal.exponentChars, ← List.append_assoc, takeWhile_stop hl 'e' (by decide),
      List.countP_append, sign_count, digits_count hd, Nat.zero_add]
  · have hn := d.digitChars_pos
    have h1 : ∀ c ∈ d.digitChars.take 1, c.isDigit = true := fun c hc => hd c (List.mem_of_mem_take hc)
    have h2 : ∀ c ∈ d.digitChars.drop 1, c.isDigit = true := fun c hc => hd c (List.mem_of_mem_drop hc)
    have hk : (if d.negative then ['-'] else []) ++ d.scientific =
        (if d.negative then ['-'] else []) ++ (d.digitChars.take 1 ++ '.' :: d.digitChars.drop 1) ++
          'e' :: (toString (d.point - 1)).toList := by
      simp only [Decimal.scientific, Decimal.exponentChars, List.append_assoc, List.cons_append]
    have hl : ∀ c ∈ (if d.negative then ['-'] else []) ++ (d.digitChars.take 1 ++ '.' :: d.digitChars.drop 1),
        (c != 'e') = true :=
      List.forall_mem_append.mpr ⟨hs, List.forall_mem_append.mpr ⟨fun c hc => hp c (h1 c hc),
        List.forall_mem_cons.mpr ⟨by decide, fun c hc => hp c (h2 c hc)⟩⟩⟩
    rw [ht, hk, takeWhile_stop hl 'e' (by decide), List.countP_append, List.countP_append, sign_count,
      List.countP_cons_of_neg (p := Char.isDigit) (a := '.') (by decide), digits_count h1, digits_count h2,
      List.length_take, List.length_drop]
    omega

private theorem number_mantissa {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d)) :
    d.digitChars.length ≤ (cs.takeWhile fun c => c != 'e' && c != 'E').countP Char.isDigit := by
  obtain ⟨neg, whole, f, e, fraction, exponent, rfl, hw, hf, he, hv⟩ := h
  have hp : ∀ c : Char, c.isDigit = true → (c != 'e' && c != 'E') = true := fun c hc =>
    Bool.and_eq_true_iff.mpr ⟨(digit_marks hc).1, (digit_marks hc).2.1⟩
  have hl : ∀ c ∈ (if neg then ['-'] else []) ++ whole, (c != 'e' && c != 'E') = true :=
    List.forall_mem_append.mpr ⟨sign_holds (by decide) neg, fun c hc => hp c (hw.1.2 c hc)⟩
  cases hf with
  | none =>
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, hc, -⟩
    · simp [Rfc8259.numberOf] at hv
    · simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, Value.decimal.injEq] at hv
      have hb : d.digitChars.length ≤ whole.length + 0 := digitChars_le hw (fd := []) (by simp) hv
      rw [List.append_nil, takeWhile_stop hl c (marker_stop hc), List.countP_append, sign_count,
        digits_count hw.1.2]
      omega
  | @some fd hfd =>
    have hm : ∀ c ∈ (if neg then ['-'] else []) ++ whole ++ '.' :: fd, (c != 'e' && c != 'E') = true :=
      List.forall_mem_append.mpr ⟨hl, List.forall_mem_cons.mpr ⟨by decide, fun c hc => hp c (hfd.2 c hc)⟩⟩
    have hn : ((if neg then ['-'] else []) ++ whole ++ '.' :: fd).countP Char.isDigit =
        whole.length + fd.length := by
      rw [List.countP_append, List.countP_append, sign_count,
        List.countP_cons_of_neg (p := Char.isDigit) (a := '.') (by decide), digits_count hw.1.2,
        digits_count hfd.2, Nat.zero_add]
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, hc, -⟩
    · simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, Value.decimal.injEq] at hv
      rw [List.append_nil, takeWhile_all hm, hn]
      exact digitChars_le hw hfd.2 hv
    · simp only [Rfc8259.numberOf, Option.getD_some, Value.decimal.injEq] at hv
      rw [takeWhile_stop hm c (marker_stop hc), hn]
      exact digitChars_le hw hfd.2 hv

theorem integer_shortest {cs : List Char} {n : Int} (h : Rfc8259.Number cs (.integer n)) :
    (toString n).length ≤ cs.length := by
  obtain ⟨neg, whole, f, e, fraction, exponent, rfl, hw, hf, he, hv⟩ := h
  cases hf with
  | none =>
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, -, -⟩
    · simp only [Rfc8259.numberOf, Option.getD_none, List.append_nil, Value.integer.injEq] at hv
      subst hv
      have h1 := digits_toDigits_length hw.1
      have h2 := signed_length neg (Rfc8259.digitsValue whole)
      simp only [List.length_append, List.length_nil]
      omega
    · simp [Rfc8259.numberOf] at hv
  | some hfd =>
    rcases exponent_cases he with ⟨rfl, rfl⟩ | ⟨v, c, t, rfl, rfl, -, -⟩ <;> simp [Rfc8259.numberOf] at hv

namespace Decimal

theorem text_shortest {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d)) :
    d.text.length ≤ cs.length :=
  (decimal_lower h).1

theorem text_exponent {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d))
    (hd : 'e' ∈ d.text.toList) (he : 'e' ∉ cs) (hE : 'E' ∉ cs) : d.text.length < cs.length := by
  have h1 := text_lt_plain hd
  have h2 := (decimal_lower h).2.1 he hE
  omega

theorem text_point {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d))
    (hd : '.' ∈ d.text.toList) (he : 'e' ∈ d.text.toList) (hp : '.' ∉ cs) : d.text.length < cs.length := by
  have h1 := text_lt_scaled hd he
  have h2 := (decimal_lower h).2.2 hp
  omega

theorem text_chars (d : Decimal) : ∀ c ∈ d.text.toList, c.isDigit = true ∨ c = '-' ∨ c = '.' ∨ c = 'e' := by
  intro c hc
  have hsign : c ∈ (if d.negative then ['-'] else [] : List Char) →
      c.isDigit = true ∨ c = '-' ∨ c = '.' ∨ c = 'e' := fun h => .inr (.inl (sign_chars _ c h))
  rcases text_cases d with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ <;> rw [ht, List.mem_append] at hc <;>
    rcases hc with hc | hc
  · exact hsign hc
  · rcases plain_chars d c hc with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · exact hsign hc
  · rcases scaled_chars d c hc with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · exact hsign hc
  · exact scientific_chars d c hc

theorem text_digits {cs : List Char} {d : Decimal} (h : Rfc8259.Number cs (.decimal d)) (he : 'e' ∈ d.text.toList) :
    (d.text.toList.takeWhile (· != 'e')).countP Char.isDigit ≤
      (cs.takeWhile fun c => c != 'e' && c != 'E').countP Char.isDigit :=
  Nat.le_trans (Nat.le_of_eq (text_mantissa he)) (number_mantissa h)

theorem text_whole (d : Decimal) (hp : '.' ∈ d.text.toList) (he : 'e' ∈ d.text.toList) :
    (d.text.toList.takeWhile (· != '.')).countP Char.isDigit = 1 := by
  have hn := d.digitChars_pos
  have hd : ∀ c ∈ d.digitChars.take 1, c.isDigit = true := fun c hc =>
    d.digitChars_whole.1.2 c (List.mem_of_mem_take hc)
  have hl : ∀ c ∈ (if d.negative then ['-'] else []) ++ d.digitChars.take 1, (c != '.') = true :=
    List.forall_mem_append.mpr ⟨sign_holds (by decide) _, fun c hc => (digit_marks (hd c hc)).2.2⟩
  rcases text_cases d with ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩
  · rw [ht] at he
    exact absurd he (exponent_not_mem_plain d)
  · rw [ht] at hp
    exact absurd hp (point_not_mem_scaled d)
  · rw [ht, Decimal.scientific, ← List.append_assoc, takeWhile_stop hl '.' (by decide), List.countP_append,
      sign_count, digits_count hd, List.length_take]
    omega

end Decimal

end ExactJSON
