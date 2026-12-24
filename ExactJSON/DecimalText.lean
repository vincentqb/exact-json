module

public import ExactJSON.NumberText
public import ExactJSON.Normalize

public section

namespace ExactJSON

theorem span_loop_text (p : Char → Bool) : ∀ (text rest acc : List Char), (∀ c ∈ text, p c = true) →
    (∀ c t, rest = c :: t → p c = false) → List.span.loop p (text ++ rest) acc = (acc.reverse ++ text, rest)
  | [], rest, acc, _, hrest => by
    cases rest with
    | nil => simp [List.span.loop]
    | cons c t => simp [List.span.loop, hrest c t rfl]
  | c :: text, rest, acc, htext, hrest => by
    simp only [List.cons_append, List.span.loop, htext c (by simp)]
    rw [span_loop_text p text rest (c :: acc) (fun d hd => htext d (by simp [hd])) hrest]
    simp

theorem span_digits (text rest : List Char) (htext : ∀ c ∈ text, c.isDigit = true)
    (hrest : ∀ c t, rest = c :: t → c.isDigit = false) : (text ++ rest).span Char.isDigit = (text, rest) := by
  have := span_loop_text Char.isDigit text rest [] htext hrest
  simpa [List.span] using this

theorem intToString_toList (s : Int) :
    (toString s).toList = (if 0 ≤ s then [] else ['-']) ++ Nat.toDigits 10 s.natAbs := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · rename_i h
    simp only [List.nil_append, Nat.toList_repr]
    congr 1
    omega
  · rename_i h
    simp only [String.toList_append, Nat.toList_repr]
    rw [show "-".toList = ['-'] from rfl]
    congr 2
    omega

theorem digitsValue_append (l1 l2 : List Char) :
    Rfc8259.digitsValue (l1 ++ l2) = Nat.ofDigitChars 10 l2 (Rfc8259.digitsValue l1) := by
  simp only [Rfc8259.digitsValue_eq]
  rw [Nat.ofDigitChars_append]

namespace Rfc8259

private theorem digit_numberChar {c : Char} (h : c.isDigit = true) : isNumberChar c = true := by
  simp [isNumberChar, h]

private theorem exponent_chars {e : List Char} {x : Option Int} (h : Exponent e x) :
    ∀ c ∈ e, isNumberChar c = true := by
  intro c hc
  cases h with
  | none => simp at hc
  | plain he hd =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · rcases he with rfl | rfl <;> rfl
    · exact digit_numberChar (hd.2 c hc)
  | plus he hd =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · rcases he with rfl | rfl <;> rfl
    · rfl
    · exact digit_numberChar (hd.2 c hc)
  | minus he hd =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · rcases he with rfl | rfl <;> rfl
    · rfl
    · exact digit_numberChar (hd.2 c hc)

theorem number_chars {cs : List Char} {v : Value} (h : Number cs v) : ∀ c ∈ cs, isNumberChar c = true := by
  obtain ⟨neg, whole, f, e, fr, ex, rfl, hw, hf, he, -⟩ := h
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · cases neg <;> simp at hc
    subst hc
    rfl
  · exact digit_numberChar (hw.1.2 c hc)
  · cases hf with
    | none => simp at hc
    | some hd =>
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · rfl
      · exact digit_numberChar (hd.2 c hc)
  · exact exponent_chars he c hc

theorem number_head {cs : List Char} {v : Value} (h : Number cs v) :
    ∃ c t, cs = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
  obtain ⟨neg, whole, f, e, fr, ex, rfl, hw, -, -, -⟩ := h
  cases neg
  · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hw.1.1
    exact ⟨c, t ++ f ++ e, by simp, .inr (hw.1.2 c List.mem_cons_self)⟩
  · exact ⟨'-', whole ++ f ++ e, by simp, .inl rfl⟩

theorem number_value {cs : List Char} {v : Value} (h : Number cs v) : numberValue cs = .ok v := by
  obtain ⟨neg, whole, f, e, fr, ex, rfl, hw, hf, he, rfl⟩ := h
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hw.1.1
  have hc : c.isDigit = true := hw.1.2 c List.mem_cons_self
  have hcm : c ≠ '-' := by rintro rfl; simp at hc
  have he' : ∀ d t, e = d :: t → d.isDigit = false := by
    intro d t hdt
    cases he with
    | none => cases hdt
    | plain hx _ | plus hx _ | minus hx _ =>
      simp only [List.cons.injEq] at hdt
      obtain ⟨rfl, -⟩ := hdt
      rcases hx with rfl | rfl <;> rfl
  have hfe : ∀ d t, f ++ e = d :: t → d.isDigit = false := by
    intro d t hdt
    cases hf with
    | none => exact he' d t hdt
    | some _ =>
      simp only [List.cons_append, List.cons.injEq] at hdt
      obtain ⟨rfl, -⟩ := hdt
      rfl
  have hspan1 := span_digits (c :: w) (f ++ e) hw.1.2 hfe
  unfold numberValue
  split
  rename_i signed t sign
  have hst : signed = neg ∧ t = c :: w ++ f ++ e := by
    unfold numberSign at sign
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_assoc, List.cons_append] at sign <;> (try split at sign) <;> simp_all
  obtain ⟨rfl, rfl⟩ := hst
  rw [List.append_assoc, hspan1]
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_right (by
    have h0 := hw.2
    intro hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
    have := h0 hz.1
    rw [this] at hz
    simp at hz)]
  have hsg : ∀ (d : Char) (ds : List Char), d.isDigit = true → exponentSign (d :: ds) = (false, d :: ds) := by
    intro d ds hd
    have hdm : d ≠ '-' := by rintro rfl; simp at hd
    have hdp : d ≠ '+' := by rintro rfl; simp at hd
    exact exponentSign.eq_3 _ (fun t h => hdm (List.cons.inj h).1) (fun t h => hdp (List.cons.inj h).1)
  have hexp : ∀ {ds : List Char}, Digits ds → List.span Char.isDigit ds = (ds, []) := by
    intro ds hd
    have := span_digits ds [] hd.2 (fun _ _ h => nomatch h)
    rwa [List.append_nil] at this
  cases hf with
  | none =>
    cases he with
    | none => rfl
    | plain hx hd =>
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hd.1
      rcases hx with rfl | rfl <;> simp [hsg d ds (hd.2 d List.mem_cons_self), hexp hd, numberOf]
    | plus hx hd =>
      rcases hx with rfl | rfl <;> simp [exponentSign, hexp hd, hd.1, numberOf]
    | minus hx hd =>
      rcases hx with rfl | rfl <;> simp [exponentSign, hexp hd, hd.1, numberOf]
  | some hd =>
    rename_i ds
    have hsp := span_digits ds e hd.2 he'
    cases he with
    | none =>
      rw [List.append_nil] at hsp
      simp [hsp, hd.1, numberOf]
    | plain hx hd2 =>
      obtain ⟨d, ds2, rfl⟩ := List.exists_cons_of_ne_nil hd2.1
      rcases hx with rfl | rfl <;> simp [hsp, hd.1, hsg d ds2 (hd2.2 d List.mem_cons_self), hexp hd2, numberOf]
    | plus hx hd2 =>
      rcases hx with rfl | rfl <;> simp [hsp, hd.1, exponentSign, hexp hd2, hd2.1, numberOf]
    | minus hx hd2 =>
      rcases hx with rfl | rfl <;> simp [hsp, hd.1, exponentSign, hexp hd2, hd2.1, numberOf]

end Rfc8259

theorem toDigits_whole (m : Nat) : Rfc8259.Whole (Nat.toDigits 10 m) := by
  refine ⟨⟨Nat.toDigits_ne_nil, fun c h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h⟩, fun h => ?_⟩
  cases m with
  | zero => exact Nat.toDigits_zero 10
  | succ m => exact absurd h (toDigits_head?_ne_zero (m + 1) (by omega))

private theorem exponent_toString (s : Int) : Rfc8259.Exponent ('e' :: (toString s).toList) (some s) := by
  have hz := (toDigits_whole s.natAbs).1
  have hev : Rfc8259.digitsValue (Nat.toDigits 10 s.natAbs) = s.natAbs :=
    (Rfc8259.digitsValue_eq _).trans Nat.ofDigitChars_ten_toDigits
  rw [intToString_toList]
  by_cases hs : 0 ≤ s
  · have h := Rfc8259.Exponent.plain (e := 'e') (.inl rfl) hz
    rw [hev, show ((s.natAbs : Nat) : Int) = s by omega] at h
    simpa [hs] using h
  · have h := Rfc8259.Exponent.minus (e := 'e') (.inl rfl) hz
    rw [hev, show -((s.natAbs : Nat) : Int) = s by omega] at h
    simpa [hs] using h

theorem integer_number (n : Int) : Rfc8259.Number (toString n).toList (.integer n) := by
  have hval : Rfc8259.digitsValue (Nat.toDigits 10 n.natAbs) = n.natAbs :=
    (Rfc8259.digitsValue_eq _).trans Nat.ofDigitChars_ten_toDigits
  rw [intToString_toList]
  refine ⟨decide (n < 0), _, [], [], none, none, ?_, toDigits_whole n.natAbs, .none, .none, ?_⟩
  · by_cases h : 0 ≤ n <;> simp [h, show (n < 0) ↔ ¬0 ≤ n from Int.not_le.symm]
  · simp only [Rfc8259.numberOf, Option.getD_none, List.append_nil, hval]
    by_cases h : n < 0 <;> simp [h] <;> omega

private theorem decimal_of (d : Decimal) (j n : Nat) (q : Int) (hn : n = d.digits * 10 ^ j) (hq : q = d.exponent - j) :
    Value.decimal d = .decimal (Decimal.normalize (if d.negative then -(n : Int) else n) q) := by
  subst hn hq
  rw [show (if d.negative then -((d.digits * 10 ^ j : Nat) : Int) else ((d.digits * 10 ^ j : Nat) : Int)) =
    d.mantissa * 10 ^ j by rw [← Decimal.signed_digits d]; cases d.negative <;> simp [Int.neg_mul],
    Decimal.normalize_of_normal]

private theorem ofDigitChars_zeros (a init : Nat) :
    Nat.ofDigitChars 10 (List.replicate a '0') init = init * 10 ^ a := by
  induction a generalizing init with
  | zero => simp [Nat.ofDigitChars_nil]
  | succ a ih =>
    rw [List.replicate_succ, Nat.ofDigitChars_cons, ih, Nat.pow_succ]
    simp [Nat.mul_comm, Nat.mul_assoc]

theorem digitsValue_zeros_append (a : Nat) (l : List Char) :
    Rfc8259.digitsValue (List.replicate a '0' ++ l) = Rfc8259.digitsValue l := by
  rw [digitsValue_append, Rfc8259.digitsValue_eq (List.replicate a '0'), ofDigitChars_zeros, Nat.zero_mul,
    Rfc8259.digitsValue_eq l]

theorem digitsValue_append_zeros (l : List Char) (b : Nat) :
    Rfc8259.digitsValue (l ++ List.replicate b '0') = Rfc8259.digitsValue l * 10 ^ b := by
  rw [digitsValue_append, ofDigitChars_zeros]

private theorem marked_number (d : Decimal) (padded e : List Char) (w j : Nat) (x : Option Int)
    (hwhole : Rfc8259.Whole (padded.take w)) (hfrac : Rfc8259.Digits (padded.drop w)) (hexp : Rfc8259.Exponent e x)
    (hvalue : Rfc8259.digitsValue padded = d.digits * 10 ^ j)
    (hscale : x.getD 0 - ((padded.drop w).length : Int) = d.exponent - j) :
    Rfc8259.Number ((if d.negative then ['-'] else []) ++ (padded.take w ++ '.' :: (padded.drop w ++ e)))
      (.decimal d) := by
  refine ⟨d.negative, padded.take w, '.' :: padded.drop w, e, some (padded.drop w), x, by simp, hwhole,
    .some hfrac, hexp, ?_⟩
  cases x <;> simp only [Rfc8259.numberOf, Option.getD_some, List.take_append_drop, hvalue] <;>
    exact decimal_of d j _ _ rfl hscale

namespace Decimal

theorem digitChars_whole (d : Decimal) : Rfc8259.Whole d.digitChars := toDigits_whole d.digits

theorem digitChars_value (d : Decimal) : Rfc8259.digitsValue d.digitChars = d.digits :=
  (Rfc8259.digitsValue_eq _).trans Nat.ofDigitChars_ten_toDigits

theorem digitChars_pos (d : Decimal) : 0 < d.digitChars.length := List.length_pos_iff.mpr d.digitChars_whole.1.1

theorem scaled_length (d : Decimal) : d.scaled.length = d.digitChars.length + 1 + (toString d.exponent).length := by
  simp only [scaled, exponentChars, List.length_append, List.length_cons, String.length_toList]
  omega

theorem scientific_length (d : Decimal) :
    d.scientific.length = d.digitChars.length + 2 + (toString (d.point - 1)).length := by
  have := d.digitChars_pos
  simp only [scientific, exponentChars, List.length_append, List.length_cons, List.length_take, List.length_drop,
    String.length_toList]
  omega

theorem scaled_number (d : Decimal) :
    Rfc8259.Number ((if d.negative then ['-'] else []) ++ d.scaled) (.decimal d) := by
  refine ⟨d.negative, d.digitChars, [], _, none, _, by simp [scaled, exponentChars], d.digitChars_whole, .none,
    exponent_toString d.exponent, ?_⟩
  simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, List.append_nil, List.length_nil,
    d.digitChars_value]
  exact decimal_of d 0 _ _ (by simp) (by simp)

theorem scientific_number (d : Decimal) (h : 2 ≤ d.digitChars.length) :
    Rfc8259.Number ((if d.negative then ['-'] else []) ++ d.scientific) (.decimal d) := by
  have hw := d.digitChars_whole
  have hv := d.digitChars_value
  unfold scientific point
  generalize d.digitChars = ds at h hw hv ⊢
  refine marked_number d ds (exponentChars _) 1 0 (some _) ⟨⟨?_, fun c hc => hw.1.2 c (List.mem_of_mem_take hc)⟩, ?_⟩
    ⟨?_, fun c hc => hw.1.2 c (List.mem_of_mem_drop hc)⟩ (exponent_toString _) (by simpa using hv) ?_
  · intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at this
    omega
  · intro h0
    match ds, h0 with
    | c :: t, h0 =>
      simp only [List.take_succ_cons, List.take_zero, List.head?_cons, Option.some.injEq] at h0 ⊢
      rw [h0]
  · intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this
    omega
  · simp only [Option.getD_some, List.length_drop]
    omega

theorem plain_number (d : Decimal) :
    Rfc8259.Number ((if d.negative then ['-'] else []) ++ d.plain) (.decimal d) := by
  have hw := d.digitChars_whole
  have hv := d.digitChars_value
  have hz : d.digitChars = ['0'] → d.exponent = 0 := fun h0 => by
    have h : d.digits = 0 := by
      rw [← hv, h0, Rfc8259.digitsValue_eq]
      simp [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
    rw [Decimal.eq_zero h]
  unfold plain point
  generalize d.digitChars = ds at hw hv hz ⊢
  have hne : ds ≠ [] := hw.1.1
  have hzero : Rfc8259.Digits ['0'] := ⟨by simp, by decide⟩
  dsimp only
  by_cases hp : 1 ≤ (ds.length : Int) + d.exponent
  · rw [show (1 - ((ds.length : Int) + d.exponent)).toNat = 0 by omega, List.replicate_zero, List.nil_append]
    generalize hb : (d.exponent + 1).toNat = b
    generalize hwd : (max ((ds.length : Int) + d.exponent) 1).toNat = w
    have hdig : ∀ c ∈ ds ++ List.replicate b '0', c.isDigit = true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hw.1.2 c hc
      · rw [List.eq_of_mem_replicate hc]
        rfl
    have := marked_number d (ds ++ List.replicate b '0') [] w b none
      ⟨⟨?_, fun c hc => hdig c (List.mem_of_mem_take hc)⟩, ?_⟩ ⟨?_, fun c hc => hdig c (List.mem_of_mem_drop hc)⟩ .none
      (by rw [digitsValue_append_zeros, hv]) ?_
    · simpa using this
    · intro hnil
      rcases List.take_eq_nil_iff.mp hnil with h | h
      · omega
      · exact hne (List.append_eq_nil_iff.mp h).1
    · intro h0
      rw [List.head?_take, ite_eq_right (by omega), List.head?_append] at h0
      obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at h0
      subst h0
      have ht : '0' :: t = ['0'] := hw.2 rfl
      have he := hz ht
      rw [ht] at hwd ⊢
      rw [show b = 1 by simp [← hb, he], show w = 1 by simp [← hwd, he]]
      rfl
    · intro hnil
      have := List.drop_eq_nil_iff.mp hnil
      simp only [List.length_append, List.length_replicate] at this
      omega
    · simp only [Option.getD_none, List.length_drop, List.length_append, List.length_replicate]
      omega
  · obtain ⟨a, ha⟩ : ∃ a, (1 - ((ds.length : Int) + d.exponent)).toNat = a + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [ha, show (d.exponent + 1).toNat = 0 by have := List.length_pos_iff.mpr hne; omega, List.replicate_zero,
      List.append_nil, show (max ((ds.length : Int) + d.exponent) 1).toNat = 1 by omega]
    have hdig : ∀ c ∈ List.replicate a '0' ++ ds, c.isDigit = true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]
        rfl
      · exact hw.1.2 c hc
    have := marked_number d (List.replicate (a + 1) '0' ++ ds) [] 1 0 none (by
        simp only [List.replicate_succ, List.cons_append, List.take_succ_cons, List.take_zero]
        exact ⟨hzero, fun _ => rfl⟩)
      (by
        rw [List.replicate_succ]
        exact ⟨by simp [hne], fun c hc => hdig c (by simpa using hc)⟩) .none
      (by rw [digitsValue_zeros_append, hv]; simp) (by
        simp only [Option.getD_none, List.length_drop, List.length_append, List.length_replicate]
        omega)
    simpa using this

end Decimal

theorem decimal_number (d : Decimal) : Rfc8259.Number d.text.toList (.decimal d) := by
  unfold Decimal.text
  rw [String.toList_ofList]
  by_cases h1 : d.plainLength ≤ d.scaled.length ∧ d.plainLength ≤ d.scientific.length
  · rw [ite_eq_left h1]
    exact d.plain_number
  · rw [ite_eq_right h1]
    by_cases h2 : d.scaled.length ≤ d.scientific.length
    · rw [ite_eq_left h2]
      exact d.scaled_number
    · rw [ite_eq_right h2]
      refine d.scientific_number ?_
      refine Decidable.byContradiction fun hlt => h2 ?_
      have hpos := d.digitChars_pos
      rw [d.scaled_length, d.scientific_length, Decimal.point,
        show ((d.digitChars.length : Nat) : Int) + d.exponent - 1 = d.exponent by omega]
      omega

theorem Decimal.text_spells : Spells Decimal.text := decimal_number

end ExactJSON
