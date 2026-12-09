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

/-- The digits of a natural number are a whole part of RFC 8259's grammar: no `0` leads but `0` itself. -/
theorem toDigits_whole (m : Nat) : Rfc8259.Whole (Nat.toDigits 10 m) := by
  refine ⟨⟨Nat.toDigits_ne_nil, fun c h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h⟩, fun h => ?_⟩
  cases m with
  | zero => exact Nat.toDigits_zero 10
  | succ m => exact absurd h (toDigits_head?_ne_zero (m + 1) (by omega))

private theorem whole_orZero_take {ds : List Char} (h : Rfc8259.Whole ds) (p : Nat) :
    Rfc8259.Whole (if ds.take p = [] then ['0'] else ds.take p) := by
  split
  · exact ⟨⟨by simp, by decide⟩, fun _ => rfl⟩
  · rename_i hne
    refine ⟨⟨hne, fun c hc => h.1.2 c (List.mem_of_mem_take hc)⟩, fun h0 => ?_⟩
    have hp : p ≠ 0 := by rintro rfl; simp at hne
    rw [List.head?_take, ite_eq_right hp] at h0
    rw [h.2 h0] at hne ⊢
    cases p with
    | zero => contradiction
    | succ p => simp

private theorem digits_orZero {cs : List Char} (h : ∀ c ∈ cs, c.isDigit = true) :
    Rfc8259.Digits (if cs = [] then ['0'] else cs) := by
  split
  · exact ⟨by simp, by decide⟩
  · rename_i hne
    exact ⟨hne, h⟩

/-- The `0` written on a side of the point with no digit adds nothing to the digits' value. -/
private theorem digitsValue_orZero (A B : List Char) :
    Rfc8259.digitsValue ((if A = [] then ['0'] else A) ++ B) = Rfc8259.digitsValue (A ++ B) := by
  split
  · rename_i h
    rw [h, digitsValue_append, List.nil_append, Rfc8259.digitsValue_eq ['0'], Rfc8259.digitsValue_eq B]
    simp [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
  · rfl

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

/-- An integer's text is a number of RFC 8259's grammar, which holds the integer. -/
theorem integer_number (n : Int) : Rfc8259.Number (toString n).toList (.integer n) := by
  have hval : Rfc8259.digitsValue (Nat.toDigits 10 n.natAbs) = n.natAbs :=
    (Rfc8259.digitsValue_eq _).trans Nat.ofDigitChars_ten_toDigits
  rw [intToString_toList]
  refine ⟨decide (n < 0), _, [], [], none, none, ?_, toDigits_whole n.natAbs, .none, .none, ?_⟩
  · by_cases h : 0 ≤ n <;> simp [h, show (n < 0) ↔ ¬0 ≤ n from Int.not_le.symm]
  · simp only [Rfc8259.numberOf, Option.getD_none, List.append_nil, hval]
    by_cases h : n < 0 <;> simp [h] <;> omega

/-- A decimal's text is a number of RFC 8259's grammar, which holds the decimal. -/
theorem decimal_number (d : Decimal) : Rfc8259.Number d.text.toList (.decimal d) := by
  have hw := toDigits_whole d.digits
  have hval : Rfc8259.digitsValue (Nat.toDigits 10 d.digits) = d.digits :=
    (Rfc8259.digitsValue_eq _).trans Nat.ofDigitChars_ten_toDigits
  have hd : ∀ (j n : Nat) (q : Int), n = d.digits * 10 ^ j → q = d.exponent - j →
      Value.decimal d = .decimal (Decimal.normalize (if d.negative then -(n : Int) else n) q) := by
    rintro j n q rfl rfl
    rw [show (if d.negative then -((d.digits * 10 ^ j : Nat) : Int) else ((d.digits * 10 ^ j : Nat) : Int)) =
      d.mantissa * 10 ^ j by rw [← Decimal.signed_digits d]; cases d.negative <;> simp [Int.neg_mul],
      Decimal.normalize_of_normal]
  unfold Decimal.text
  dsimp only
  rw [String.toList_ofList]
  generalize Nat.toDigits 10 d.digits = ds at hw hval
  by_cases hfix : 0 ≤ (ds.length : Int) + d.exponent ∧ d.exponent ≤ 0
  · rw [ite_eq_left hfix]
    have hlen : (ds.drop ((ds.length : Int) + d.exponent).toNat).length = (-d.exponent).toNat := by
      rw [List.length_drop]
      omega
    generalize ((ds.length : Int) + d.exponent).toNat = p at hlen
    refine ⟨d.negative, _, _, [], some (if ds.drop p = [] then ['0'] else ds.drop p), none, by simp,
      whole_orZero_take hw p, .some (digits_orZero fun c h => hw.1.2 c (List.mem_of_mem_drop h)), .none, ?_⟩
    simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none]
    by_cases hb : ds.drop p = []
    · rw [hb] at hlen
      rw [List.take_of_length_le (List.drop_eq_nil_iff.mp hb), hb, ite_eq_right hw.1.1, ite_eq_left rfl,
        digitsValue_append, hval]
      refine hd 1 _ _ (by simp [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil, Nat.mul_comm]) ?_
      simp only [List.length_nil, List.length_singleton] at hlen ⊢
      omega
    · rw [ite_eq_right hb, digitsValue_orZero, List.take_append_drop, hval, hlen]
      exact hd 0 _ _ (by simp) (by omega)
  · rw [ite_eq_right hfix]
    refine ⟨d.negative, ds, [], _, none, _, by simp, hw, .none, exponent_toString d.exponent, ?_⟩
    simp only [Rfc8259.numberOf, Option.getD_some, Option.getD_none, List.append_nil, List.length_nil, hval]
    exact hd 0 _ _ (by simp) (by simp)

end ExactJSON
