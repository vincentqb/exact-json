module

public import ExactJSONPatch.Pointer
meta import ExactJSON.Kill

/-!
`Pointer.parse?` is the inverse of `Pointer.text` (`pointer_parse`): reading a token's escaped characters gives back
its characters (`readTokens_escaped`), so the text of a pointer parses as the pointer; and whatever `readTokens` reads
is the tokens whose escaped characters, each after a `/` but the first, are what it read (`readTokens_sound`), so a
text that parses is the text of what it parses as.

An array index of RFC 6901, section 4, is the text `toString i` of a natural number `i`: `arrayIndex?` reads
`toString i` as `i` (`arrayIndex_toString`), and reads nothing else as `i` (`eq_toString_of_arrayIndex`), since its
digits do not begin with `0`.
-/

public section

namespace ExactJSON

namespace Pointer

/-- The characters that the character `c` of a token is written as in a pointer's text. -/
def escChar (c : Char) : List Char := if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]

theorem toList_escape (t : String) : (escape t).toList = t.toList.flatMap escChar := by
  rw [escape, String.toList_join, List.flatMap_map]
  congr 1
  funext c
  by_cases h₁ : c = '~'
  · subst h₁; rfl
  · by_cases h₂ : c = '/'
    · subst h₂; rfl
    · simp [escChar, h₁, h₂, Char.toString_eq_singleton]

theorem toList_text (p : Pointer) : p.text.toList = p.tokens.flatMap fun t => '/' :: t.toList.flatMap escChar := by
  rw [text, String.toList_join, List.flatMap_map]
  congr 1
  funext t
  rw [String.toList_append, toList_escape]
  rfl

theorem readTokens_nil (cur : List Char) (acc : List String) :
    readTokens [] cur acc = some (String.ofList cur.reverse :: acc).reverse := by
  rw [readTokens]

theorem readTokens_slash (cs cur : List Char) (acc : List String) :
    readTokens ('/' :: cs) cur acc = readTokens cs [] (String.ofList cur.reverse :: acc) := by
  rw [readTokens.eq_def]
  simp

theorem readTokens_tilde0 (cs cur : List Char) (acc : List String) :
    readTokens ('~' :: '0' :: cs) cur acc = readTokens cs ('~' :: cur) acc := by
  rw [readTokens.eq_def]
  simp

theorem readTokens_tilde1 (cs cur : List Char) (acc : List String) :
    readTokens ('~' :: '1' :: cs) cur acc = readTokens cs ('/' :: cur) acc := by
  rw [readTokens.eq_def]
  simp

theorem readTokens_other {c : Char} (h₁ : c ≠ '/') (h₂ : c ≠ '~') (cs cur : List Char) (acc : List String) :
    readTokens (c :: cs) cur acc = readTokens cs (c :: cur) acc := by
  rw [readTokens.eq_def]
  simp [h₁, h₂]

/-- Reading the escaped characters of a token adds its characters to the token being read. -/
theorem readTokens_escaped (cs : List Char) (acc : List String) :
    ∀ (t cur : List Char), readTokens (t.flatMap escChar ++ cs) cur acc = readTokens cs (t.reverse ++ cur) acc
  | [], cur => rfl
  | c :: t, cur => by
    rw [List.flatMap_cons, List.append_assoc, List.reverse_cons, List.append_assoc, List.singleton_append]
    by_cases h₁ : c = '~'
    · subst h₁
      rw [show escChar '~' = ['~', '0'] from rfl, List.cons_append, List.cons_append, List.nil_append,
        readTokens_tilde0, readTokens_escaped cs acc t]
    · by_cases h₂ : c = '/'
      · subst h₂
        rw [show escChar '/' = ['~', '1'] from rfl, List.cons_append, List.cons_append, List.nil_append,
          readTokens_tilde1, readTokens_escaped cs acc t]
      · rw [show escChar c = [c] by simp [escChar, h₁, h₂], List.cons_append, List.nil_append,
          readTokens_other h₂ h₁, readTokens_escaped cs acc t]

/-- The characters after the first `/` of the text of the tokens `t :: ts`. -/
def body (t : String) (ts : List String) : List Char :=
  t.toList.flatMap escChar ++ ts.flatMap fun u => '/' :: u.toList.flatMap escChar

theorem readTokens_body (ts : List String) : ∀ (t : String) (acc : List String),
    readTokens (body t ts) [] acc = some (acc.reverse ++ t :: ts) := by
  induction ts with
  | nil =>
    intro t acc
    have h := readTokens_escaped [] acc t.toList []
    rw [List.append_nil, List.append_nil] at h
    rw [body, List.flatMap_nil, List.append_nil, h, readTokens_nil, List.reverse_reverse, String.ofList_toList]
    simp
  | cons u ts ih =>
    intro t acc
    rw [body, List.flatMap_cons, List.cons_append, readTokens_escaped, List.append_nil, readTokens_slash,
      List.reverse_reverse, String.ofList_toList]
    have := ih u (t :: acc)
    rw [body] at this
    rw [this]
    simp

theorem parse_text (p : Pointer) : parse? p.text = some p := by
  obtain ⟨ts⟩ := p
  cases ts with
  | nil =>
    have h : (text ⟨[]⟩).toList = [] := by simp [toList_text]
    simp only [parse?, h]
  | cons t ts =>
    have h : (text ⟨t :: ts⟩).toList = '/' :: body t ts := by
      rw [toList_text]
      simp [body]
    simp only [parse?, h, ite_true, readTokens_body]
    rfl

/-- What `readTokens` reads is the tokens before, the token being read with the characters `w` that follow, and the
tokens `us` after: the characters it read are the escaped characters of `w`, then of each of `us` after a `/`. -/
theorem readTokens_sound : ∀ (cs cur : List Char) (acc ts : List String), readTokens cs cur acc = some ts →
    ∃ w us, ts = acc.reverse ++ String.ofList (cur.reverse ++ w) :: us ∧
      cs = w.flatMap escChar ++ us.flatMap fun u => '/' :: u.toList.flatMap escChar
  | [], cur, acc, ts, h => by
    rw [readTokens_nil, Option.some.injEq] at h
    subst h
    exact ⟨[], [], by simp, rfl⟩
  | c :: cs, cur, acc, ts, h => by
    by_cases h₁ : c = '/'
    · subst h₁
      rw [readTokens_slash] at h
      obtain ⟨w, us, rfl, rfl⟩ := readTokens_sound cs [] _ ts h
      refine ⟨[], String.ofList w :: us, by simp, ?_⟩
      simp [String.toList_ofList]
    · by_cases h₂ : c = '~'
      · subst h₂
        match cs, h with
        | d :: ds, h =>
          by_cases h₃ : d = '0'
          · subst h₃
            rw [readTokens_tilde0] at h
            obtain ⟨w, us, rfl, rfl⟩ := readTokens_sound ds ('~' :: cur) acc ts h
            exact ⟨'~' :: w, us, by simp, by simp [escChar]⟩
          · by_cases h₄ : d = '1'
            · subst h₄
              rw [readTokens_tilde1] at h
              obtain ⟨w, us, rfl, rfl⟩ := readTokens_sound ds ('/' :: cur) acc ts h
              exact ⟨'/' :: w, us, by simp, by simp [escChar]⟩
            · rw [readTokens.eq_def] at h
              simp [h₃, h₄] at h
        | [], h =>
          rw [readTokens.eq_def] at h
          simp at h
      · rw [readTokens_other h₁ h₂] at h
        obtain ⟨w, us, rfl, rfl⟩ := readTokens_sound cs (c :: cur) acc ts h
        exact ⟨c :: w, us, by simp, by simp [escChar, h₁, h₂]⟩

theorem text_of_parse {s : String} {p : Pointer} (h : parse? s = some p) : p.text = s := by
  rw [parse?] at h
  apply String.toList_inj.mp
  split at h
  · rename_i hs
    rw [Option.some.injEq] at h
    subst h
    rw [hs]
    simp [toList_text]
  · rename_i c cs hs
    split at h
    · rename_i hc
      subst hc
      obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w, us, rfl, rfl⟩ := readTokens_sound cs [] [] ts hts
      rw [hs, toList_text]
      simp [String.toList_ofList]
    · cases h

end Pointer

theorem pointer_parse (s : String) (p : Pointer) : Pointer.parse? s = some p ↔ p.text = s :=
  ⟨Pointer.text_of_parse, fun h => h ▸ Pointer.parse_text p⟩

theorem pointer_parse_rejects_none : kill% pointer_parse (Pointer.parse? := fun _ => none) := by
  intro h
  cases (h "" ⟨[]⟩).mpr (by simp [Pointer.text])

/-! ### Array indices -/

private theorem char_le_iff {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]
  rfl

/-- The first digit of a positive number is not `0`. -/
private theorem toDigits_head {n : Nat} (h : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ '1' ≤ c ∧ c ≤ '9' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i hn
      refine ⟨n.digitChar, [], rfl, ?_⟩
      rw [char_le_iff, char_le_iff, Nat.toNat_digitChar_of_lt_ten hn]
      simp only [Char.reduceToNat]
      omega
    · rename_i hn
      obtain ⟨c, cs, hc, h1, h9⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, cs ++ [(n % 10).digitChar], by rw [hc]; rfl, h1, h9⟩

/-- The number that the digits `ds` write after the digits of `n`. -/
private def digitsValue (n : Nat) (ds : List Char) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) n

private theorem digitChar_of_isDigit {d : Char} (h : d.isDigit = true) : (d.toNat - '0'.toNat).digitChar = d := by
  have hd := Char.isDigit_iff_toNat.mp h
  simp only [Char.reduceToNat] at hd ⊢
  apply Char.toNat_inj.mp
  rw [Nat.toNat_digitChar_of_lt_ten (by omega)]
  omega

/-- The digits of a positive number, then digits `ds`, are the digits of the number they write together. -/
private theorem toDigits_digitsValue : ∀ (ds : List Char) (n : Nat), 0 < n → ds.all Char.isDigit = true →
    Nat.toDigits 10 (digitsValue n ds) = Nat.toDigits 10 n ++ ds
  | [], n, _, _ => by simp [digitsValue]
  | d :: ds, n, hn, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at hd
    have hdlt : d.toNat - '0'.toNat < 10 := by
      have := Char.isDigit_iff_toNat.mp hd.1
      simp only [Char.reduceToNat] at this ⊢
      omega
    have h := toDigits_digitsValue ds (10 * n + (d.toNat - '0'.toNat)) (by omega) hd.2
    rw [← Nat.toDigits_append_toDigits (by decide) hn hdlt, Nat.toDigits_of_lt_base hdlt,
      digitChar_of_isDigit hd.1] at h
    simpa [digitsValue] using h

theorem arrayIndex_toString (i : Nat) : arrayIndex? (toString i) = some i := by
  rw [arrayIndex?, Nat.toString_eq_repr, Nat.toList_repr]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.toDigits_zero]
    simp
  · obtain ⟨c, cs, hc, h1, h9⟩ := toDigits_head hi
    have hd : ∀ d ∈ Nat.toDigits 10 i, d.isDigit = true := fun d hd => Nat.isDigit_of_mem_toDigits (by decide)
      (by decide) hd
    have hv : (c :: cs).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0 = i := by
      rw [← hc]
      have := @Nat.ofDigitChars_ten_toDigits i
      rwa [Nat.ofDigitChars_eq_foldl] at this
    rw [hc]
    split
    next h0 =>
      obtain ⟨rfl, -⟩ := List.cons.inj h0
      exact absurd h1 (by decide)
    next d ds _ h0 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h0
      rw [ite_eq_left ⟨h1, h9, List.all_eq_true.mpr fun x hx => hd x (hc ▸ List.mem_cons_of_mem _ hx)⟩, hv]
    next h0 => cases h0

/-- `arrayIndex?` reads only `toString i` as the index `i`. -/
theorem eq_toString_of_arrayIndex {t : String} {i : Nat} (h : arrayIndex? t = some i) : t = toString i := by
  apply String.toList_inj.mp
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  rw [arrayIndex?] at h
  split at h
  next ht =>
    cases h
    rw [ht, Nat.toDigits_zero]
  next c cs _ ht =>
    split at h
    next hc =>
      cases h
      rw [ht]
      have hc0 : 0 < c.toNat - '0'.toNat := by
        have := char_le_iff.mp hc.1
        simp only [Char.reduceToNat] at this ⊢
        omega
      have hc10 : c.toNat - '0'.toNat < 10 := by
        have := char_le_iff.mp hc.2.1
        simp only [Char.reduceToNat] at this ⊢
        omega
      have hcd : c.isDigit = true := by
        apply Char.isDigit_iff_toNat.mpr
        have := char_le_iff.mp hc.1
        have := char_le_iff.mp hc.2.1
        simp only [Char.reduceToNat] at *
        omega
      have := toDigits_digitsValue cs _ hc0 hc.2.2
      rw [Nat.toDigits_of_lt_base hc10, digitChar_of_isDigit hcd] at this
      simpa [digitsValue] using this.symm
    next => cases h
  next => cases h

end ExactJSON
