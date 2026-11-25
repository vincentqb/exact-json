module

public import ExactJSON.CanonScanner
public import ExactJSON.DecimalText
public import ExactJSON.Normalize
public import ExactJSON.Write

public section

namespace ExactJSON

namespace CScan

@[simp] theorem run_nil (st : State) : run st [] = some st := rfl

theorem run_cons (st : State) (c : Char) (cs : List Char) : run st (c :: cs) = (step st c).bind (run · cs) := by
  simp [run, List.foldlM_cons]

theorem run_append (st : State) (xs ys : List Char) : run st (xs ++ ys) = (run st xs).bind (run · ys) := by
  simp [run, List.foldlM_append]

@[simp] private theorem mode_deliver (st : State) (v : Value) : (deliver st v).mode = .after := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem budget_deliver (st : State) (v : Value) : (deliver st v).budget = st.budget := by
  rcases st with ⟨b, fs, r, m⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

@[simp] private theorem deliver_mode (st : State) (m : Mode) (v : Value) :
    deliver { st with mode := m } v = deliver st v := by
  rcases st with ⟨b, fs, r, m'⟩
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private def escText (cs : List Char) : List Char := cs.flatMap fun c => (escapeChar c).toList

private theorem escText_nil : escText [] = [] := rfl

private theorem escText_append (xs ys : List Char) : escText (xs ++ ys) = escText xs ++ escText ys := by
  simp [escText, List.flatMap_append]

private theorem escText_cons (c : Char) (cs : List Char) : escText (c :: cs) = (escapeChar c).toList ++ escText cs := by
  simp [escText]

private theorem write_string (s : String) : (write (.string s)).toList = '"' :: (escText s.toList ++ ['"']) := by
  simp [write, stringText, String.toList_append, String.toList_join, escText, List.flatMap_map]

private theorem write_array (items : List Value) :
    (write (.array ⟨items⟩)).toList = '[' :: ((writeItems items).toList ++ [']']) := by
  simp [write, String.toList_append]

private theorem write_table (ms : List (String × Value)) :
    (write (.table ⟨ms⟩)).toList = '{' :: ((writeMembers ms).toList ++ ['}']) := by
  simp [write, String.toList_append]

private theorem raw_escape {c : Char} (h : raw c = true) : (escapeChar c).toList = [c] := by
  simp only [raw, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h8 : c ≠ '\x08' := fun e => by subst e; simp [mustEscape] at h3
  have h9 : c ≠ '\t' := fun e => by subst e; simp [mustEscape] at h3
  have h10 : c ≠ '\n' := fun e => by subst e; simp [mustEscape] at h3
  have h12 : c ≠ '\x0c' := fun e => by subst e; simp [mustEscape] at h3
  have h13 : c ≠ '\r' := fun e => by subst e; simp [mustEscape] at h3
  simp [escapeChar, h1, h2, h3, h8, h9, h10, h12, h13]

private theorem short_escape {x d : Char} (h : short? x = some d) : (escapeChar d).toList = ['\\', x] := by
  unfold short? at h
  split at h
  · cases h; rename_i e; subst e; decide
  · split at h
    · cases h; rename_i e; subst e; decide
    · split at h
      · cases h; rename_i e; subst e; decide
      · split at h
        · cases h; rename_i e; subst e; decide
        · split at h
          · cases h; rename_i e; subst e; decide
          · split at h
            · cases h; rename_i e; subst e; decide
            · split at h
              · cases h; rename_i e; subst e; decide
              · cases h

private theorem short_lt {x d : Char} (h : short? x = some d) : d.toNat ≤ 0x5C := by
  unfold short? at h
  repeat' (first | (split at h <;> try (cases h; decide)) | cases h)

private def hexDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, code => hexDigits k (code / 16) ++ [hexChar (code % 16)]

private theorem uCode_lt {n : Nat} (h : uCode n = true) : n ≤ 0x2029 := by
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

private theorem uCode_valid {n : Nat} (h : uCode n = true) : n.isValidChar := by
  have := uCode_lt h
  left
  omega

private theorem toNat_ofNat_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem uCode_mustEscape {n : Nat} (h : uCode n = true) : mustEscape (Char.ofNat n) = true := by
  have hv := toNat_ofNat_valid (uCode_valid h)
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [mustEscape, hv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem uCode_escape {n : Nat} (h : uCode n = true) :
    (escapeChar (Char.ofNat n)).toList = '\\' :: 'u' :: hexDigits 4 n := by
  have hv := toNat_ofNat_valid (uCode_valid h)
  have hm := uCode_mustEscape h
  have hne : ∀ d : Char, d.toNat ≠ n → Char.ofNat n ≠ d := fun d hd e => hd (by rw [← e, hv])
  have hu := h
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  have e1 : Char.ofNat n ≠ '"' := hne _ (by simp; omega)
  have e2 : Char.ofNat n ≠ '\\' := hne _ (by simp; omega)
  have e3 : Char.ofNat n ≠ '\x08' := hne _ (by simp; omega)
  have e4 : Char.ofNat n ≠ '\t' := hne _ (by simp; omega)
  have e5 : Char.ofNat n ≠ '\n' := hne _ (by simp; omega)
  have e6 : Char.ofNat n ≠ '\x0c' := hne _ (by simp; omega)
  have e7 : Char.ofNat n ≠ '\r' := hne _ (by simp; omega)
  simp only [escapeChar, e1, e2, e3, e4, e5, e6, e7, hm, ite_false, ite_true, hv, String.toList_append]
  simp [hexDigits, Nat.div_div_eq_div_mul]

private theorem escape_cases (c : Char) :
    (raw c = true ∧ (escapeChar c).toList = [c]) ∨ (∃ x, short? x = some c ∧ (escapeChar c).toList = ['\\', x]) ∨
      (uCode c.toNat = true ∧ Char.ofNat c.toNat = c ∧ (escapeChar c).toList = '\\' :: 'u' :: hexDigits 4 c.toNat) := by
  by_cases h1 : c = '"'
  · subst h1; exact .inr (.inl ⟨'"', rfl, by decide⟩)
  by_cases h2 : c = '\\'
  · subst h2; exact .inr (.inl ⟨'\\', rfl, by decide⟩)
  by_cases h3 : c = '\x08'
  · subst h3; exact .inr (.inl ⟨'b', rfl, by decide⟩)
  by_cases h4 : c = '\t'
  · subst h4; exact .inr (.inl ⟨'t', rfl, by decide⟩)
  by_cases h5 : c = '\n'
  · subst h5; exact .inr (.inl ⟨'n', rfl, by decide⟩)
  by_cases h6 : c = '\x0c'
  · subst h6; exact .inr (.inl ⟨'f', rfl, by decide⟩)
  by_cases h7 : c = '\r'
  · subst h7; exact .inr (.inl ⟨'r', rfl, by decide⟩)
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  cases hm : mustEscape c
  · left
    refine ⟨by simp [raw, h1, h2, hm], ?_⟩
    simp [escapeChar, h1, h2, h3, h4, h5, h6, h7, hm]
  · right; right
    have hu : uCode c.toNat = true := by
      have ne : ∀ d : Char, c ≠ d → c.toNat ≠ d.toNat := fun d hd e => hd (Char.ext (UInt32.toNat_inj.mp e))
      have n3 := ne _ h3; have n4 := ne _ h4; have n5 := ne _ h5; have n6 := ne _ h6; have n7 := ne _ h7
      simp only [mustEscape, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp at n3 n4 n5 n6 n7
      omega
    refine ⟨hu, hc, ?_⟩
    have := uCode_escape hu
    rwa [hc] at this

private theorem floor_le {o o' : Order} {c : Char} (h : o.next c = some o') : floor o ≤ c.toNat := by
  cases o with
  | free => exact Nat.zero_le _
  | pre rest =>
    cases rest with
    | nil => exact Nat.zero_le _
    | cons d r =>
      simp only [Order.next] at h
      simp only [floor]
      split at h
      · rename_i hlt; exact Nat.le_of_lt hlt
      · split at h
        · rename_i he; subst he; exact Nat.le_refl _
        · cases h

private theorem lowerHex_hexChar {n : Nat} (h : n < 16) : lowerHex? (hexChar n) = some n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
    n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem uAny_of {lo hi n : Nat} (h1 : lo ≤ n) (h2 : n ≤ hi) (h : uCode n = true) : uAny lo hi = true := by
  simp only [uCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [uAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem run_escapeChar (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : List Char)
    {o o' : Order} {c : Char} (h : o.next c = some o') :
    run ⟨b, fs, r, .string key held .none o⟩ (escapeChar c).toList =
      some ⟨b, fs, r, .string key (c :: held) .none o'⟩ := by
  have hf := floor_le h
  rcases escape_cases c with ⟨hr, he⟩ | ⟨x, hx, he⟩ | ⟨hu, hc, he⟩
  · rw [he]
    have h1 : c ≠ '"' := by intro e; subst e; simp [raw] at hr
    have h2 : c ≠ '\\' := by intro e; subst e; simp [raw] at hr
    simp [run_cons, step, stepString, h1, h2, hr, addChar, h]
  · rw [he]
    have hl := short_lt hx
    have hxu : x ≠ 'u' := by intro e; subst e; simp [short?] at hx
    simp [run_cons, step, stepString, hxu, hx, addChar, h, show floor o ≤ 0x2029 by omega]
  · rw [he]
    have hlt := uCode_lt hu
    have d1 : c.toNat / 4096 < 16 := by omega
    have d2 : c.toNat / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
    have d3 : c.toNat / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
    have d4 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have e1 : 0 * 16 + c.toNat / 4096 = c.toNat / 4096 := by omega
    have e2 : c.toNat / 4096 * 16 + c.toNat / 256 % 16 = c.toNat / 256 := by omega
    have e3 : c.toNat / 256 * 16 + c.toNat / 16 % 16 = c.toNat / 16 := by omega
    have e4 : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
    have u1 : uAny (max (c.toNat / 4096 * 16 ^ (3 - 0)) (floor o)) ((c.toNat / 4096 + 1) * 16 ^ (3 - 0) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    have u2 : uAny (max (c.toNat / 256 * 16 ^ (3 - 1)) (floor o)) ((c.toNat / 256 + 1) * 16 ^ (3 - 1) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    have u3 : uAny (max (c.toNat / 16 * 16 ^ (3 - 2)) (floor o)) ((c.toNat / 16 + 1) * 16 ^ (3 - 2) - 1) = true :=
      uAny_of (n := c.toNat) (by simp; omega) (by simp; omega) hu
    simp only [hexDigits, Nat.div_div_eq_div_mul, List.nil_append, List.cons_append]
    rw [show 16 * 16 = 256 by rfl, show 256 * 16 = 4096 by rfl, Nat.mod_eq_of_lt d1]
    simp only [run_cons, step, stepString, show floor o ≤ 0x2029 by omega, ite_true, Option.bind_some,
      show ('\\' : Char) ≠ '"' by decide, lowerHex_hexChar d1, lowerHex_hexChar d2,
      lowerHex_hexChar d3, lowerHex_hexChar d4, ite_false, show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide,
      show (2 : Nat) ≠ 3 by decide, e1, e2, e3, e4, u1, u2, u3, hu, addChar, hc, h, Option.map_some, run_nil]

private def orun (o : Order) (cs : List Char) : Option Order := cs.foldlM Order.next o

private theorem orun_cons (o : Order) (c : Char) (cs : List Char) : orun o (c :: cs) = (o.next c).bind (orun · cs) := by
  simp [orun, List.foldlM_cons]

private theorem orun_free : ∀ cs : List Char, orun .free cs = some .free
  | [] => rfl
  | c :: cs => by rw [orun_cons]; exact orun_free cs

private theorem orun_prefix : ∀ (h r : List Char), orun (.pre (h ++ r)) h = some (.pre r)
  | [], r => rfl
  | c :: h, r => by
    rw [orun_cons]
    simp only [List.cons_append, Order.next, Char.lt_irrefl, ite_false, ite_true, Option.bind_some]
    exact orun_prefix h r

private theorem orun_lt : ∀ {p k : List Char}, p < k → orun (.pre p) k = some .free
  | [], c :: k, _ => by rw [orun_cons]; simp [Order.next, orun_free]
  | d :: p, c :: k, h => by
    rw [orun_cons]
    rcases List.cons_lt_cons_iff.mp h with hl | ⟨rfl, hl⟩
    · simp [Order.next, hl, orun_free]
    · simp only [Order.next, Char.lt_irrefl, ite_false, ite_true, Option.bind_some]
      exact orun_lt hl

private theorem orun_spec : ∀ {p l : List Char} {o : Order}, orun (.pre p) l = some o →
    (o = .free ∧ p < l) ∨ (∃ r, o = .pre r ∧ p = l ++ r)
  | p, [], o, h => by
    simp only [orun, List.foldlM_nil] at h
    cases h
    exact .inr ⟨p, rfl, rfl⟩
  | [], c :: l, o, h => by
    rw [orun_cons] at h
    simp only [Order.next, Option.bind_some, orun_free, Option.some.injEq] at h
    exact .inl ⟨h.symm, List.nil_lt_cons c l⟩
  | d :: p, c :: l, o, h => by
    rw [orun_cons] at h
    simp only [Order.next] at h
    split at h
    · rename_i hlt
      rw [Option.bind_some, orun_free, Option.some.injEq] at h
      exact .inl ⟨h.symm, List.cons_lt_cons_iff.mpr (.inl hlt)⟩
    · split at h
      · rename_i he
        subst he
        rw [Option.bind_some] at h
        rcases orun_spec h with ⟨rfl, hlt⟩ | ⟨r, rfl, rfl⟩
        · exact .inl ⟨rfl, List.cons_lt_cons_iff.mpr (.inr ⟨rfl, hlt⟩)⟩
        · exact .inr ⟨r, rfl, rfl⟩
      · cases h

private theorem run_escText (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) :
    ∀ (cs held : List Char) {o o' : Order}, orun o cs = some o' →
      run ⟨b, fs, r, .string key held .none o⟩ (escText cs) = some ⟨b, fs, r, .string key (cs.reverse ++ held) .none o'⟩
  | [], held, o, o', h => by
    simp only [orun, List.foldlM_nil] at h
    cases h
    rfl
  | c :: cs, held, o, o', h => by
    rw [orun_cons] at h
    cases hn : o.next c with
    | none => rw [hn] at h; cases h
    | some o₁ =>
      rw [hn, Option.bind_some] at h
      rw [escText_cons, run_append, run_escapeChar b fs r key held hn, Option.bind_some,
        run_escText b fs r key cs (c :: held) h]
      simp

private def Lead (P : List Char) : Prop := P ≠ [] ∧ (∀ c ∈ P, c.isDigit = true) ∧ P.head? ≠ some '0'

private theorem digit_bounds {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have := Char.isDigit_iff_toNat.mp h
  simpa using this

private theorem digit_char {c : Char} (h : c.isDigit = true) : (c.toNat - 48).digitChar = c := by
  have hb := digit_bounds h
  apply Char.ext
  apply UInt32.toNat_inj.mp
  show (c.toNat - 48).digitChar.toNat = c.toNat
  rw [Nat.toNat_digitChar_of_lt_ten (by omega)]
  omega

private theorem toDigits_ofDigitChars : ∀ (cs : List Char) (init : Nat), 0 < init → (∀ c ∈ cs, c.isDigit = true) →
    Nat.toDigits 10 (Nat.ofDigitChars 10 cs init) = Nat.toDigits 10 init ++ cs
  | [], init, _, _ => by simp
  | c :: cs, init, hi, hd => by
    have hc := hd c List.mem_cons_self
    have hb := digit_bounds hc
    rw [Nat.ofDigitChars_cons, toDigits_ofDigitChars cs _ (by omega) (fun x hx => hd x (List.mem_cons_of_mem _ hx)),
      ← Nat.toDigits_append_toDigits (by decide) hi (show c.toNat - '0'.toNat < 10 by simp; omega),
      Nat.toDigits_of_lt_base (show c.toNat - '0'.toNat < 10 by simp; omega)]
    simp [digit_char hc]

private theorem toDigits_digitsValue {P : List Char} (h : Lead P) : Nat.toDigits 10 (Rfc8259.digitsValue P) = P := by
  obtain ⟨hne, hd, h0⟩ := h
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hb := digit_bounds hc
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hpos : 0 < c.toNat - 48 := by
    rcases Nat.eq_or_lt_of_le hb.1 with e | e
    · exact absurd (Char.ext (UInt32.toNat_inj.mp (show c.toNat = '0'.toNat by simp; omega))) hc0
    · omega
  unfold Rfc8259.digitsValue
  rw [Nat.ofDigitChars_cons,
    toDigits_ofDigitChars cs _ (by simpa using hpos) (fun x hx => hd x (List.mem_cons_of_mem _ hx)),
    Nat.toDigits_of_lt_base (show 10 * 0 + (c.toNat - '0'.toNat) < 10 by simp; omega)]
  simp [digit_char hc]

private theorem digitsValue_pos {P : List Char} (h : Lead P) : 0 < Rfc8259.digitsValue P := by
  rcases Nat.eq_zero_or_pos (Rfc8259.digitsValue P) with e | e
  · have := toDigits_digitsValue h
    rw [e] at this
    exact absurd (by rw [← this, Nat.toDigits_zero]; rfl) h.2.2
  · exact e

private theorem digitsValue_snoc (P : List Char) (c : Char) :
    Rfc8259.digitsValue (P ++ [c]) = Rfc8259.digitsValue P * 10 + (c.toNat - 48) := by
  rw [digitsValue_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
  simp [Nat.mul_comm]

private theorem digitsValue_mod {P : List Char} {c : Char} (hc : c.isDigit = true) :
    Rfc8259.digitsValue (P ++ [c]) % 10 = c.toNat - 48 := by
  rw [digitsValue_snoc]
  have := digit_bounds hc
  omega

private theorem exists_snoc {P : List Char} (h : P ≠ []) : ∃ Q c, P = Q ++ [c] :=
  ⟨P.dropLast, P.getLast h, (List.dropLast_concat_getLast h).symm⟩

private theorem normal_of_last {P : List Char} (hP : Lead P) (hl : P.getLast? ≠ some '0') (q : Int) :
    Decimal.Normal (Rfc8259.digitsValue P) q := by
  apply Decimal.normal_of_mod
  obtain ⟨hne, hd, -⟩ := hP
  obtain ⟨Q, c, rfl⟩ := exists_snoc hne
  rw [digitsValue_mod (hd c (by simp))]
  have hb := digit_bounds (hd c (by simp))
  intro e
  apply hl
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  congr 1
  exact Char.ext (UInt32.toNat_inj.mp (show c.toNat = '0'.toNat by simp; omega))

private def body (ds : List Char) (q : Int) : List Char :=
  let n := ds.length
  let sci : Int := q + n - 1
  if -4 ≤ sci ∧ sci < 16 then
    if sci ≥ n - 1 then ds ++ Decimal.zeros (sci - (n - 1) : Int).toNat ++ ['.', '0']
    else if 0 ≤ sci then ds.take (sci.toNat + 1) ++ ['.'] ++ ds.drop (sci.toNat + 1)
    else ['0', '.'] ++ Decimal.zeros ((-sci).toNat - 1) ++ ds
  else
    ds.take 1 ++ ['.'] ++ (if n = 1 then ['0'] else ds.drop 1) ++ ['e'] ++ (toString sci).toList

private def sign (neg : Bool) : List Char := if neg then ['-'] else []

private theorem text_lead {neg : Bool} {J : List Char} (hJ : Lead J) {q : Int}
    (h : Decimal.Normal (Rfc8259.digitsValue J) q) :
    (write (.decimal ⟨neg, Rfc8259.digitsValue J, q, h⟩)).toList = sign neg ++ body J q := by
  have hpos := digitsValue_pos hJ
  simp only [write, Decimal.text, Nat.pos_iff_ne_zero.mp hpos, ite_false, String.toList_ofList, sign, body]
  rw [toDigits_digitsValue hJ]

private theorem write_zero (neg : Bool) :
    (write (.decimal ⟨neg, 0, 0, by decide⟩)).toList = sign neg ++ ['0', '.', '0'] := by
  cases neg <;> rfl

private theorem lead_append {P F : List Char} (hP : Lead P) (hF : ∀ c ∈ F, c.isDigit = true) : Lead (P ++ F) := by
  obtain ⟨hne, hd, h0⟩ := hP
  refine ⟨by simp [hne], fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact hd c h
    · exact hF c h
  · obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa using h0

private theorem strip_lead : ∀ (k : Nat) (P : List Char), P.length = k → Lead P →
    ∃ J z, P = J ++ Decimal.zeros z ∧ Lead J ∧ J.getLast? ≠ some '0'
  | k, P, hk, hP => by
    obtain ⟨Q, c, rfl⟩ := exists_snoc hP.1
    by_cases hc : c = '0'
    · subst hc
      cases Q with
      | nil => exact absurd (by rfl) hP.2.2
      | cons a Q =>
        have hQ : Lead (a :: Q) :=
          ⟨by simp, fun x hx => hP.2.1 x (List.mem_append_left _ hx), by simpa using hP.2.2⟩
        obtain ⟨J, z, hJ, hlead, hl⟩ := strip_lead (k - 1) (a :: Q) (by simp at hk ⊢; omega) hQ
        refine ⟨J, z + 1, ?_, hlead, hl⟩
        rw [hJ]
        simp [Decimal.zeros, List.replicate_succ']
    · exact ⟨Q ++ [c], 0, by simp [Decimal.zeros], hP, by simpa using hc⟩
  termination_by k => k
  decreasing_by all_goals (simp at hk; omega)

private theorem text_point (neg : Bool) {P : List Char} (hP : Lead P) (hlen : P.length ≤ 16) :
    ∃ v, (write v).toList = sign neg ++ P ++ ['.', '0'] ∧ ∃ d, v = .decimal d := by
  obtain ⟨J, z, rfl, hJ, hl⟩ := strip_lead _ P rfl hP
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue J, z, normal_of_last hJ hl z⟩, ?_, _, rfl⟩
  rw [text_lead hJ]
  have hn : 1 ≤ J.length := List.length_pos_iff.mpr hJ.1
  simp only [Decimal.zeros, List.length_append, List.length_replicate] at hlen
  simp only [body, List.append_assoc]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 2
  simp only [Decimal.zeros]
  congr 2
  omega

private theorem text_frac (neg : Bool) {P F : List Char} (hP : Lead P) (hlen : P.length ≤ 16) (hF : F ≠ [])
    (hFd : ∀ c ∈ F, c.isDigit = true) (hl : F.getLast? ≠ some '0') :
    ∃ v, (write v).toList = sign neg ++ P ++ '.' :: F ∧ ∃ d, v = .decimal d := by
  have hJ := lead_append hP hFd
  have hl' : (P ++ F).getLast? ≠ some '0' := by
    obtain ⟨Q, c, rfl⟩ := exists_snoc hF
    simpa [← List.append_assoc] using hl
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue (P ++ F), -(F.length : Int), normal_of_last hJ hl' _⟩, ?_, _, rfl⟩
  rw [text_lead hJ]
  have hn : 1 ≤ P.length := List.length_pos_iff.mpr hP.1
  have hf : 1 ≤ F.length := List.length_pos_iff.mpr hF
  simp only [body, List.length_append]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have e : (-(F.length : Int) + ((P.length + F.length : Nat) : Int) - 1).toNat + 1 = P.length := by omega
  rw [e, List.take_left' rfl, List.drop_left' rfl]
  simp

private theorem text_small (neg : Bool) {k : Nat} (hk : k ≤ 3) {D : List Char} (hD : Lead D)
    (hl : D.getLast? ≠ some '0') :
    ∃ v, (write v).toList = sign neg ++ ['0', '.'] ++ Decimal.zeros k ++ D ∧ ∃ d, v = .decimal d := by
  refine ⟨.decimal ⟨neg, Rfc8259.digitsValue D, -((k + D.length : Nat) : Int), normal_of_last hD hl _⟩, ?_, _, rfl⟩
  rw [text_lead hD]
  have hn : 1 ≤ D.length := List.length_pos_iff.mpr hD.1
  simp only [body]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : (-(-((k + D.length : Nat) : Int) + (D.length : Int) - 1)).toNat - 1 = k := by omega
  rw [e]
  simp

private theorem body_sci {ds : List Char} {q : Int} (h : ¬(-4 ≤ q + ds.length - 1 ∧ q + ds.length - 1 < 16)) :
    body ds q = ds.take 1 ++ ['.'] ++ (if ds.length = 1 then ['0'] else ds.drop 1) ++ ['e'] ++
      (toString (q + ds.length - 1)).toList := by
  simp only [body]
  rw [ite_eq_right h]

private theorem text_sci (neg : Bool) {c : Char} (hc : c.isDigit = true) (hc0 : c ≠ '0') {M : List Char}
    (hM : M = ['0'] ∨ (M ≠ [] ∧ (∀ x ∈ M, x.isDigit = true) ∧ M.getLast? ≠ some '0')) {e : Int} (he : 16 ≤ e ∨ e ≤ -5) :
    ∃ v, (write v).toList = sign neg ++ c :: '.' :: M ++ 'e' :: (toString e).toList ∧ ∃ d, v = .decimal d := by
  have hc1 : Lead [c] := ⟨by simp, by simp [hc], by simpa using hc0⟩
  rcases hM with rfl | ⟨hne, hd, hl⟩
  · refine ⟨.decimal ⟨neg, Rfc8259.digitsValue [c], e, normal_of_last hc1 (by simpa using hc0) _⟩, ?_, _, rfl⟩
    rw [text_lead hc1, body_sci (by simp; omega), show e + (([c] : List Char).length : Int) - 1 = e by simp]
    simp
  · have hJ : Lead (c :: M) :=
      ⟨by simp, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hc) (hd x), by simpa using hc0⟩
    have hl' : (c :: M).getLast? ≠ some '0' := by
      obtain ⟨Q, x, rfl⟩ := exists_snoc hne
      have e1 : (c :: (Q ++ [x])).getLast? = some x := by
        rw [show c :: (Q ++ [x]) = (c :: Q) ++ [x] from rfl, List.getLast?_concat]
      rw [e1]
      rwa [List.getLast?_concat] at hl
    have hlen := List.length_pos_iff.mpr hne
    refine ⟨.decimal ⟨neg, Rfc8259.digitsValue (c :: M), e - (M.length : Int), normal_of_last hJ hl' _⟩, ?_, _, rfl⟩
    rw [text_lead hJ, body_sci (by simp; omega),
      show e - (M.length : Int) + ((c :: M).length : Int) - 1 = e by simp; omega,
      ite_eq_right (show ¬(c :: M).length = 1 by simp; omega)]
    simp

private theorem write_int (neg : Bool) {P : List Char} (hP : Lead P) :
    (write (.integer (if neg then -(Rfc8259.digitsValue P : Int) else Rfc8259.digitsValue P))).toList =
      sign neg ++ P := by
  have hpos := digitsValue_pos hP
  simp only [write]
  rw [intToString_toList]
  cases neg
  · simp only [Bool.false_eq_true, ite_false, Int.natAbs_natCast, sign]
    rw [ite_eq_left (by omega), toDigits_digitsValue hP]
  · simp only [ite_true, sign, Int.natAbs_neg, Int.natAbs_natCast]
    rw [ite_eq_right (by omega), toDigits_digitsValue hP]

private theorem numFinal_of_write {n : Num} {v : Value} (hw : (write v).toList = n.token.reverse)
    (hv : (∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) : numFinal n = some v := by
  have hn : Rfc8259.numberValue (write v).toList = .ok v := by
    rcases hv with ⟨z, rfl⟩ | ⟨d, rfl⟩
    · exact numberValue_toString z
    · exact numberValue_text d
  unfold numFinal
  rw [← hw, hn]
  simp [Value.render_eq_write]

private def nrun (n : Num) : List Char → Option Num
  | [] => some n
  | c :: cs =>
    match numStep n c with
    | .next n' => nrun n' cs
    | _ => none

private theorem nrun_append (n : Num) : ∀ (xs ys : List Char), nrun n (xs ++ ys) = (nrun n xs).bind (nrun · ys)
  | [], ys => rfl
  | c :: xs, ys => by
    simp only [List.cons_append, nrun]
    cases numStep n c with
    | next n' => exact nrun_append n' xs ys
    | stop => rfl
    | dead => rfl

private theorem numberChar_digit {c : Char} (h : c.isDigit = true) : numberChar c = true := by simp [numberChar, h]

private theorem nrun_whole : ∀ (ds : List Char) (n : Num), n.phase = .whole → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token, whole := n.whole + ds.length }
  | [], n, _, _ => by simp [nrun]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, numStep, numberChar_digit hc, Bool.not_true, Bool.false_eq_true, ite_false, hp, hc, ite_true]
    rw [nrun_whole ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Option.some.injEq]
    congr 1
    omega

private theorem nrun_power : ∀ (ds : List Char) (n : Num), n.phase = .power → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token }
  | [], n, _, _ => by simp [nrun]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, numStep, numberChar_digit hc, Bool.not_true, Bool.false_eq_true, ite_false, hp, hc, ite_true]
    rw [nrun_power ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp

private def lastZeroOf (z : Bool) (ds : List Char) : Bool := (ds.getLast?.map fun x => decide (x = '0')).getD z

private def fracNum (n : Num) (ds : List Char) : Num :=
  { n with token := ds.reverse ++ n.token, frac := n.frac + ds.length, lastZero := lastZeroOf n.lastZero ds }

private theorem nrun_fraction : ∀ (ds : List Char) (n : Num), n.phase = .fraction → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some (fracNum n ds)
  | [], n, _, _ => by simp [nrun, fracNum, lastZeroOf]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, numStep, numberChar_digit hc, Bool.not_true, Bool.false_eq_true, ite_false, hp, hc, ite_true]
    rw [nrun_fraction ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    cases ds <;> simp [fracNum, lastZeroOf, List.getLast?_cons, hp] <;> omega

private theorem nrun_small : ∀ (ds : List Char) (n : Num), n.phase = .small → (∀ c ∈ ds, c.isDigit = true) →
    nrun n ds = some { n with token := ds.reverse ++ n.token, lastZero := lastZeroOf n.lastZero ds }
  | [], n, _, _ => by simp [nrun, lastZeroOf]
  | c :: ds, n, hp, hd => by
    have hc := hd c List.mem_cons_self
    simp only [nrun, numStep, numberChar_digit hc, Bool.not_true, Bool.false_eq_true, ite_false, hp, hc, ite_true]
    rw [nrun_small ds _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    cases ds <;> simp [lastZeroOf, List.getLast?_cons]

private theorem run_number_of_nrun (b : Nat) (fs : List Frame) (r : Option Value) :
    ∀ (n : Num) (cs : List Char) {n' : Num}, nrun n cs = some n' →
      run ⟨b, fs, r, .number n⟩ cs = some ⟨b, fs, r, .number n'⟩
  | n, [], n', h => by cases h; rfl
  | n, c :: cs, n', h => by
    simp only [nrun] at h
    rw [run_cons]
    simp only [step, stepNumber]
    cases e : numStep n c with
    | next n₁ =>
      rw [e] at h
      simp only [Option.bind_some]
      exact run_number_of_nrun b fs r n₁ cs h
    | stop => rw [e] at h; cases h
    | dead => rw [e] at h; cases h

private def numStart (c : Char) : Option Num :=
  if c = '-' then some ⟨['-'], .minus, 0, 0, 0, false⟩
  else if c = '0' then some ⟨['0'], .zero, 1, 0, 0, true⟩
  else if c.isDigit then some ⟨[c], .whole, 1, 0, 0, false⟩
  else none

private def tokRun : List Char → Option Num
  | [] => none
  | c :: cs => (numStart c).bind (nrun · cs)

private theorem numStart_cases {c : Char} {n : Num} (h : numStart c = some n) :
    (c = '-' ∧ n = ⟨['-'], .minus, 0, 0, 0, false⟩) ∨ (c = '0' ∧ n = ⟨['0'], .zero, 1, 0, 0, true⟩) ∨
      (c.isDigit = true ∧ c ≠ '0' ∧ n = ⟨[c], .whole, 1, 0, 0, false⟩) := by
  unfold numStart at h
  by_cases e1 : c = '-'
  · simp only [e1, ite_true, Option.some.injEq] at h
    exact .inl ⟨e1, h.symm⟩
  · simp only [e1, ite_false] at h
    by_cases e2 : c = '0'
    · simp only [e2, ite_true, Option.some.injEq] at h
      exact .inr (.inl ⟨e2, h.symm⟩)
    · simp only [e2, ite_false] at h
      by_cases e3 : c.isDigit = true
      · simp only [e3, ite_true, Option.some.injEq] at h
        exact .inr (.inr ⟨e3, e2, h.symm⟩)
      · simp [e3] at h

private theorem step_value_num (st : State) (hm : st.mode = .value) {c : Char} {n : Num} (h : numStart c = some n) :
    step st c = some { st with mode := .number n } := by
  rcases numStart_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, h0, rfl⟩
  · simp [step, hm, stepValue, startValue, startNumber]
  · simp [step, hm, stepValue, startValue, startNumber]
  · have hb := digit_bounds hd
    have ne : ∀ x : Char, x.toNat < 48 ∨ 57 < x.toNat → c ≠ x := fun x hx e => by subst e; omega
    simp [step, hm, stepValue, startValue, startNumber, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide),
      ne 'f' (by decide), ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), ne '-' (by decide), h0, hd]

private theorem run_value_tok (st : State) (hm : st.mode = .value) {t : List Char} {n : Num} (h : tokRun t = some n) :
    run st t = some { st with mode := .number n } := by
  cases t with
  | nil => cases h
  | cons c cs =>
    simp only [tokRun] at h
    cases hs : numStart c with
    | none => rw [hs] at h; cases h
    | some n₀ =>
      rw [hs, Option.bind_some] at h
      rw [run_cons, step_value_num st hm hs, Option.bind_some]
      exact run_number_of_nrun st.budget st.frames st.result n₀ cs h

private theorem numStep_token {n n₁ : Num} {c : Char} (e : numStep n c = .next n₁) : n₁.token = c :: n.token := by
  unfold numStep at e
  split at e
  · cases e
  · cases hp : n.phase <;> simp only [hp] at e <;> (repeat' split at e) <;> (cases e) <;> rfl

private theorem nrun_token : ∀ (n : Num) (cs : List Char) {n' : Num}, nrun n cs = some n' →
    n'.token = cs.reverse ++ n.token
  | n, [], n', h => by cases h; rfl
  | n, c :: cs, n', h => by
    simp only [nrun] at h
    cases e : numStep n c with
    | next n₁ =>
      rw [e] at h
      rw [nrun_token n₁ cs h, numStep_token e]
      simp
    | stop => rw [e] at h; cases h
    | dead => rw [e] at h; cases h

private theorem tokRun_token {t : List Char} {n : Num} (h : tokRun t = some n) : n.token = t.reverse := by
  cases t with
  | nil => cases h
  | cons c cs =>
    simp only [tokRun] at h
    cases hs : numStart c with
    | none => rw [hs] at h; cases h
    | some n₀ =>
      rw [hs, Option.bind_some] at h
      have h0 : n₀.token = [c] := by
        rcases numStart_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
      rw [nrun_token n₀ cs h, h0]
      simp

private theorem tokRun_append {xs : List Char} (hx : xs ≠ []) (ys : List Char) :
    tokRun (xs ++ ys) = (tokRun xs).bind (nrun · ys) := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hx
  simp only [List.cons_append, tokRun]
  cases numStart c with
  | none => rfl
  | some n => simp [nrun_append]

private theorem tokRun_lead (neg : Bool) {P : List Char} (hP : Lead P) :
    ∃ n, tokRun (sign neg ++ P) = some n ∧ n.phase = .whole ∧ n.whole = P.length := by
  obtain ⟨hne, hd, h0⟩ := hP
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
  have hcm : c ≠ '-' := by rintro rfl; simp at hc
  cases neg
  · simp only [sign, Bool.false_eq_true, ite_false, List.nil_append, tokRun, numStart, hcm, hc0, hc, ite_true,
      ite_false, Option.bind_some]
    rw [nrun_whole cs _ rfl hcs]
    exact ⟨_, rfl, rfl, by simp; omega⟩
  · simp only [sign, ite_true, List.singleton_append, tokRun, numStart, Option.bind_some, nrun, numStep,
      numberChar_digit hc, Bool.not_true, Bool.false_eq_true, ite_false, hc0, hc, ite_true]
    rw [nrun_whole cs _ rfl hcs]
    exact ⟨_, rfl, rfl, by simp; omega⟩

private theorem toDigits_lead {m : Nat} (hm : 0 < m) : Lead (Nat.toDigits 10 m) :=
  ⟨Nat.toDigits_ne_nil, fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h, toDigits_head?_ne_zero m hm⟩

private theorem toDigits_last {m : Nat} (hm : m % 10 ≠ 0) : (Nat.toDigits 10 m).getLast? ≠ some '0' := by
  rcases Nat.lt_or_ge m 10 with h | h
  · rw [Nat.toDigits_of_lt_base h]
    simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro e
    rw [Nat.digitChar_eq_zero] at e
    omega
  · rw [Nat.toDigits_of_base_le (by decide) h, List.getLast?_concat]
    simp only [ne_eq, Option.some.injEq]
    intro e
    rw [Nat.digitChar_eq_zero] at e
    exact hm e

private theorem write_int_cases (z : Int) :
    (z = 0 ∧ (write (.integer z)).toList = ['0']) ∨
      ∃ P, Lead P ∧ (write (.integer z)).toList = sign (decide (z < 0)) ++ P := by
  simp only [write]
  rw [intToString_toList]
  by_cases hz : z = 0
  · subst hz; exact .inl ⟨rfl, by simp [Nat.toDigits_zero]⟩
  · right
    refine ⟨Nat.toDigits 10 z.natAbs, toDigits_lead (by omega), ?_⟩
    by_cases hn : z < 0
    · simp [sign, hn, show ¬ 0 ≤ z by omega]
    · simp [sign, hn, show 0 ≤ z by omega]

private theorem tokRun_int (z : Int) : (tokRun (write (.integer z)).toList).isSome := by
  rcases write_int_cases z with ⟨-, h⟩ | ⟨P, hP, h⟩
  · rw [h]; rfl
  · rw [h]
    obtain ⟨n, hn, -⟩ := tokRun_lead _ hP
    rw [hn]; rfl

private theorem write_dec_cases (d : Decimal) :
    (d.digits = 0 ∧ (write (.decimal d)).toList = sign d.negative ++ ['0', '.', '0']) ∨
      (Lead (Nat.toDigits 10 d.digits) ∧ (Nat.toDigits 10 d.digits).getLast? ≠ some '0' ∧
        (write (.decimal d)).toList = sign d.negative ++ body (Nat.toDigits 10 d.digits) d.exponent) := by
  by_cases h : d.digits = 0
  · left
    refine ⟨h, ?_⟩
    simp only [write, Decimal.text, h, ite_true, String.toList_ofList, sign]
    rfl
  · right
    refine ⟨toDigits_lead (Nat.pos_of_ne_zero h), toDigits_last (Decimal.digits_mod h), ?_⟩
    simp only [write, Decimal.text, h, ite_false, String.toList_ofList, sign, body]

private theorem nrun_next {n n' : Num} {c : Char} (h : numStep n c = .next n') (cs : List Char) :
    nrun n (c :: cs) = nrun n' cs := by
  simp [nrun, h]

private theorem replicate_cons {α : Type} (a : α) (l : List α) : ∀ j : Nat,
    List.replicate j a ++ a :: l = a :: (List.replicate j a ++ l)
  | 0 => rfl
  | j + 1 => by simp only [List.replicate_succ, List.cons_append, replicate_cons a l j]

private theorem nrun_zeros : ∀ (j : Nat) (n : Num), n.phase = .zeros → n.zeros + j ≤ 3 →
    nrun n (Decimal.zeros j) = some { n with token := Decimal.zeros j ++ n.token, zeros := n.zeros + j }
  | 0, n, _, _ => by simp [nrun, Decimal.zeros]
  | j + 1, n, hp, hj => by
    have e : Decimal.zeros (j + 1) = '0' :: Decimal.zeros j := by simp [Decimal.zeros, List.replicate_succ]
    have hs : numStep n '0' = .next { n with zeros := n.zeros + 1, token := '0' :: n.token, phase := .zeros } := by
      simp only [numStep, show numberChar '0' = true by decide, Bool.not_true, Bool.false_eq_true, ite_false, hp,
        ite_true, show n.zeros < 3 by omega]
    rw [e, nrun_next hs, nrun_zeros j _ rfl (by simp; omega)]
    simp only [Decimal.zeros, replicate_cons, show n.zeros + 1 + j = n.zeros + (j + 1) by omega, hp,
      List.cons_append]

private theorem sign_append_ne (neg : Bool) {xs : List Char} (h : xs ≠ []) : sign neg ++ xs ≠ [] := by
  cases neg <;> simp [sign, h]

private theorem step_point {n : Num} (hp : n.phase = .whole) (hw : n.whole ≤ 16) :
    numStep n '.' = .next { n with token := '.' :: n.token, phase := .point } := by
  simp [numStep, numberChar, hp, hw]

private theorem step_frac {n : Num} (hp : n.phase = .point) {c : Char} (hc : c.isDigit = true) :
    numStep n c = .next { n with frac := 1, lastZero := c = '0', token := c :: n.token, phase := .fraction } := by
  simp [numStep, numberChar, hp, hc]

private theorem step_e {n : Num} (hp : n.phase = .fraction) (hw : n.whole = 1)
    (hz : (!n.lastZero || n.frac = 1) = true) :
    numStep n 'e' = .next { n with token := 'e' :: n.token, phase := .exponent } := by
  simp only [numStep, show numberChar 'e' = true by decide, Bool.not_true, Bool.false_eq_true, ite_false, hp,
    show ('e' : Char).isDigit = false by decide, ite_true, hw]
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hz
  rw [ite_eq_left (by simp; omega)]

private theorem nrun_exp_digits {n : Num} (hp : n.phase = .exponent) {P : List Char} (hP : Lead P) :
    (nrun n P).isSome := by
  obtain ⟨hne, hd, h0⟩ := hP
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcm : c ≠ '-' := by rintro rfl; simp at hc
  rw [nrun_next (n' := { n with token := c :: n.token, phase := .power })
    (by simp [numStep, numberChar_digit hc, hp, hcm, hc, hc0]),
    nrun_power cs _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
  rfl

private theorem nrun_exponent {n : Num} (hp : n.phase = .exponent) (e : Int) (he : e ≠ 0) :
    (nrun n (toString e).toList).isSome := by
  rw [intToString_toList]
  have hP := toDigits_lead (m := e.natAbs) (by omega)
  by_cases h : 0 ≤ e
  · rw [ite_eq_left h, List.nil_append]
    exact nrun_exp_digits hp hP
  · rw [ite_eq_right h, List.singleton_append,
      nrun_next (n' := { n with token := '-' :: n.token, phase := .expMinus }) (by simp [numStep, numberChar, hp])]
    obtain ⟨hne, hd, h0⟩ := hP
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
    rw [hcs] at hd h0 ⊢
    have hc := hd c List.mem_cons_self
    have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
    rw [nrun_next (n' := { n with token := c :: '-' :: n.token, phase := .power })
      (by simp [numStep, numberChar_digit hc, hc, hc0]),
      nrun_power cs _ rfl (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem lastZero_cons (f : Char) (F : List Char) :
    lastZeroOf (decide (f = '0')) F = decide ((f :: F).getLast? = some '0') := by
  cases F <;> simp [lastZeroOf, List.getLast?_cons]

private theorem tokRun_frac (neg : Bool) {P F : List Char} (hP : Lead P) (hlen : P.length ≤ 16) (hF : F ≠ [])
    (hFd : ∀ c ∈ F, c.isDigit = true) :
    ∃ n, tokRun (sign neg ++ P ++ '.' :: F) = some n ∧ n.phase = .fraction ∧ n.whole = P.length ∧
      n.frac = F.length ∧ n.lastZero = decide (F.getLast? = some '0') := by
  obtain ⟨n₁, h₁, hp₁, hw₁⟩ := tokRun_lead neg hP
  obtain ⟨f, F', rfl⟩ := List.exists_cons_of_ne_nil hF
  have hf := hFd f List.mem_cons_self
  have s1 := step_point hp₁ (show n₁.whole ≤ 16 by omega)
  have s2 := step_frac (n := { n₁ with token := '.' :: n₁.token, phase := .point }) rfl hf
  rw [tokRun_append (sign_append_ne neg hP.1), h₁, Option.bind_some, nrun_next s1, nrun_next s2,
    nrun_fraction F' _ rfl (fun x hx => hFd x (List.mem_cons_of_mem _ hx))]
  refine ⟨_, rfl, rfl, by simp [fracNum, hw₁], by simp [fracNum]; omega, ?_⟩
  simp only [fracNum]
  exact lastZero_cons f F'

private theorem step_small {n : Num} (hp : n.phase = .pointZero ∨ n.phase = .zeros) {c : Char}
    (hc : c.isDigit = true) (hc0 : c ≠ '0') :
    numStep n c = .next { n with lastZero := false, token := c :: n.token, phase := .small } := by
  rcases hp with hp | hp <;> simp [numStep, numberChar_digit hc, hp, hc, hc0]

private theorem tokRun_zero (neg : Bool) : ∃ n, tokRun (sign neg ++ ['0', '.']) = some n ∧ n.phase = .pointZero := by
  cases neg <;> exact ⟨_, rfl, rfl⟩

private theorem tokRun_small (neg : Bool) {k : Nat} (hk : k ≤ 3) {D : List Char} (hD : Lead D) :
    (tokRun (sign neg ++ (['0', '.'] ++ Decimal.zeros k ++ D))).isSome := by
  obtain ⟨n₀, h₀, hp₀⟩ := tokRun_zero neg
  obtain ⟨hne, hd, h0⟩ := hD
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c List.mem_cons_self
  have hc0 : c ≠ '0' := fun e => h0 (by simp [e])
  have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
  rw [List.append_assoc ['0', '.'], ← List.append_assoc (sign neg), tokRun_append (sign_append_ne neg (by simp)), h₀,
    Option.bind_some]
  cases k with
  | zero =>
    rw [show Decimal.zeros 0 = [] from rfl, List.nil_append, nrun_next (step_small (.inl hp₀) hc hc0),
      nrun_small cs _ rfl hcs]
    rfl
  | succ j =>
    have s : numStep n₀ '0' = .next { n₀ with zeros := 1, token := '0' :: n₀.token, phase := .zeros } := by
      simp [numStep, numberChar, hp₀]
    have s2 := step_small (n := { { n₀ with zeros := 1, token := '0' :: n₀.token, phase := .zeros } with
      token := Decimal.zeros j ++ '0' :: n₀.token, zeros := 1 + j }) (.inr rfl) hc hc0
    rw [show Decimal.zeros (j + 1) = '0' :: Decimal.zeros j by simp [Decimal.zeros, List.replicate_succ],
      List.cons_append, nrun_next s, nrun_append, nrun_zeros j _ rfl (by simp; omega), Option.bind_some,
      nrun_next s2, nrun_small cs _ rfl hcs]
    rfl

private theorem lead_take {J : List Char} (hJ : Lead J) (k : Nat) : Lead (J.take (k + 1)) := by
  obtain ⟨hne, hd, h0⟩ := hJ
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨by simp, fun x hx => hd x (List.mem_of_mem_take hx), by simpa using h0⟩

private theorem tokRun_dec (d : Decimal) : (tokRun (write (.decimal d)).toList).isSome := by
  rcases write_dec_cases d with ⟨-, h⟩ | ⟨hJ, hl, h⟩
  · rw [h]
    cases d.negative <;> rfl
  · rw [h]
    generalize Nat.toDigits 10 d.digits = J at hJ hl
    generalize d.exponent = q
    generalize d.negative = neg
    have hn : 1 ≤ J.length := List.length_pos_iff.mpr hJ.1
    have hJd : ∀ c ∈ J, c.isDigit = true := hJ.2.1
    by_cases hs : -4 ≤ q + J.length - 1 ∧ q + J.length - 1 < 16
    · simp only [body]
      rw [ite_eq_left hs]
      by_cases h1 : q + J.length - 1 ≥ J.length - 1
      · rw [ite_eq_left h1]
        generalize hz : (q + ↑J.length - 1 - (↑J.length - 1)).toNat = z
        have hzd : ∀ c ∈ Decimal.zeros z, c.isDigit = true := by
          intro c hc
          simp only [Decimal.zeros, List.mem_replicate] at hc
          rw [hc.2]
          rfl
        obtain ⟨n, hn', -⟩ := tokRun_frac neg (lead_append hJ hzd)
          (by simp [Decimal.zeros]; omega) (F := ['0']) (by simp) (by simp)
        rw [← List.append_assoc, hn']
        rfl
      · rw [ite_eq_right h1]
        by_cases h2 : 0 ≤ q + J.length - 1
        · rw [ite_eq_left h2]
          generalize hs' : (q + ↑J.length - 1).toNat = s
          obtain ⟨n, hn', -⟩ := tokRun_frac neg (lead_take hJ s) (by simp; omega) (F := J.drop (s + 1))
            (by simp; omega) (fun x hx => hJd x (List.mem_of_mem_drop hx))
          rw [List.append_assoc, List.singleton_append, ← List.append_assoc, hn']
          rfl
        · rw [ite_eq_right h2]
          exact tokRun_small neg (by omega) hJ
    · rw [body_sci hs]
      obtain ⟨c, J', rfl⟩ := List.exists_cons_of_ne_nil hJ.1
      have hc := hJd c List.mem_cons_self
      have hc0 : c ≠ '0' := fun e => hJ.2.2 (by simp [e])
      have hc1 : Lead [c] := ⟨by simp, by simp [hc], by simpa using hc0⟩
      generalize he : q + ((c :: J').length : Int) - 1 = e at hs
      have he0 : e ≠ 0 := by omega
      have hM : ∃ M, (if (c :: J').length = 1 then ['0'] else (c :: J').drop 1) = M ∧ M ≠ [] ∧
          (∀ x ∈ M, x.isDigit = true) ∧ (!decide (M.getLast? = some '0') || decide (M.length = 1)) = true := by
        cases J' with
        | nil => exact ⟨['0'], rfl, by simp, by simp, by simp⟩
        | cons a J'' =>
          refine ⟨a :: J'', by simp, by simp, fun x hx => hJd x (List.mem_cons_of_mem _ hx), ?_⟩
          have : (a :: J'').getLast? ≠ some '0' := by
            rw [List.getLast?_cons] at hl ⊢
            simpa [List.getLast?_cons] using hl
          simp [this]
      obtain ⟨M, hMe, hMne, hMd, hMz⟩ := hM
      rw [hMe]
      obtain ⟨n, hn₁, hp, hw, hfr, hlz⟩ := tokRun_frac neg hc1 (by simp) hMne hMd
      have s := step_e hp (by simpa using hw) (by rw [hfr, hlz]; exact hMz)
      rw [show sign neg ++ ((c :: J').take 1 ++ ['.'] ++ M ++ ['e'] ++ (toString e).toList) =
          (sign neg ++ [c] ++ '.' :: M) ++ 'e' :: (toString e).toList by simp,
        tokRun_append (by simp [sign]), hn₁, Option.bind_some, nrun_next s]
      exact nrun_exponent rfl e he0

private def Lands (st : State) (v : Value) (st₁ : State) : Prop :=
  flush st₁ = some (deliver st v) ∧ ∀ c, numberChar c = false → step st₁ c = stepAfter (deliver st v) c

private theorem lands_deliver (st : State) (v : Value) : Lands st v (deliver st v) :=
  ⟨by simp [flush], fun c _ => by simp [step]⟩

private theorem lands_number (st : State) {n : Num} {v : Value} (h : numFinal n = some v) :
    Lands st v { st with mode := .number n } :=
  ⟨by simp [flush, h], fun c hc => by simp [step, stepNumber, numStep, hc, h]⟩

@[simp] private theorem deliver_top (b : Nat) (r : Option Value) (m : Mode) (v : Value) :
    deliver ⟨b, [], r, m⟩ v = ⟨b, [], some v, .after⟩ := rfl

@[simp] private theorem deliver_arr (b : Nat) (items : List Value) (fs : List Frame) (r : Option Value) (m : Mode)
    (v : Value) : deliver ⟨b, .array items :: fs, r, m⟩ v = ⟨b, .array (v :: items) :: fs, r, .after⟩ := rfl

@[simp] private theorem deliver_tab (b : Nat) (ms : List (String × Value)) (key : Option String) (fs : List Frame)
    (r : Option Value) (m : Mode) (v : Value) :
    deliver ⟨b, .table ms key :: fs, r, m⟩ v = ⟨b, .table ((key.getD "", v) :: ms) key :: fs, r, .after⟩ := rfl

private theorem deliver_mk (b : Nat) (fs : List Frame) (r : Option Value) (m m' : Mode) (v : Value) :
    deliver ⟨b, fs, r, m⟩ v = deliver ⟨b, fs, r, m'⟩ v := by
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem run_word (st : State) (hm : st.mode = .value) (w : Scan.Word) :
    run st w.chars = some (deliver st w.value) := by
  cases w <;> simp [Scan.Word.chars, run_cons, step, hm, stepValue, startValue, stepLiteral, Scan.Word.value]

private theorem num_run (st : State) (hm : st.mode = .value) {v : Value}
    (hv : (∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) (hs : (tokRun (write v).toList).isSome) :
    ∃ st₁, run st (write v).toList = some st₁ ∧ Lands st v st₁ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨_, run_value_tok st hm hn, lands_number st (numFinal_of_write ?_ hv)⟩
  rw [tokRun_token hn, List.reverse_reverse]

private theorem str_run (st : State) (hm : st.mode = .value) (s : String) :
    run st (write (.string s)).toList = some (deliver st (.string s)) := by
  have h1 : step st '"' = some { st with mode := .string false [] .none .free } := by
    simp [step, hm, stepValue, startValue]
  rw [write_string, run_cons, h1, Option.bind_some, run_append,
    run_escText st.budget st.frames st.result false s.toList [] (orun_free _)]
  simp [run_cons, step, stepString, closeString, String.ofList_toList]

private theorem key_run (b : Nat) (fs : List Frame) (r : Option Value) (acc : List (String × Value))
    (key : Option String) (k : String) (hk : orun (keyOrder (.table acc key :: fs)) k.toList = some .free) :
    run ⟨b, .table acc key :: fs, r, .key⟩ (write (.string k)).toList =
      some ⟨b, .table acc (some k) :: fs, r, .colon⟩ := by
  rw [write_string, run_cons]
  simp only [step, stepKey, ite_true, Option.bind_some]
  rw [run_append, run_escText b _ r true k.toList [] hk]
  simp [run_cons, step, stepString, closeString, Order.closes, closeKey, String.ofList_toList]

private theorem valid_items : ∀ {xs : List Value}, itemsValid xs = true → ∀ x ∈ xs, x.Valid
  | [], _, _, h => by cases h
  | y :: ys, h, x, hx => by
    simp only [itemsValid, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact valid_items h.2 x hx

private theorem depth_items : ∀ {xs : List Value} {x : Value}, x ∈ xs → x.depth ≤ itemsDepth xs
  | y :: ys, x, hx => by
    simp only [itemsDepth]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_items hx) (Nat.le_max_right _ _)

private theorem valid_members : ∀ {ms : List (String × Value)}, membersValid ms = true → ∀ m ∈ ms, m.2.Valid
  | [], _, _, h => by cases h
  | (_, y) :: ys, h, m, hm => by
    simp only [membersValid, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact valid_members h.2 m hm

private theorem depth_members : ∀ {ms : List (String × Value)} {m : String × Value}, m ∈ ms →
    m.2.depth ≤ membersDepth ms
  | (_, y) :: ys, m, hm => by
    simp only [membersDepth]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_members hm) (Nat.le_max_right _ _)

private def Fresh : Option String → List String → Bool
  | none, ks => keysIncrease ks
  | some k, ks => keysIncreaseFrom k ks

private theorem fresh_cons {key : Option String} {k : String} {ks : List String} (h : Fresh key (k :: ks) = true)
    (acc : List (String × Value)) (fs : List Frame) :
    orun (keyOrder (.table acc key :: fs)) k.toList = some .free ∧ Fresh (some k) ks = true := by
  cases key with
  | none => exact ⟨orun_free _, h⟩
  | some p =>
    simp only [Fresh, keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨orun_lt (String.toList_lt_toList_iff.mpr h.1), h.2⟩

private theorem write_item1 (x : Value) : (writeItems [x]).toList = (write x).toList := rfl

private theorem write_items (x y : Value) (xs : List Value) :
    (writeItems (x :: y :: xs)).toList = (write x).toList ++ ',' :: (writeItems (y :: xs)).toList := by
  simp [writeItems]

private theorem write_member1 (k : String) (x : Value) :
    (writeMembers [(k, x)]).toList = (write (.string k)).toList ++ ':' :: (write x).toList := by
  simp [writeMembers, write]

private theorem write_members (k : String) (x : Value) (m : String × Value) (ms : List (String × Value)) :
    (writeMembers ((k, x) :: m :: ms)).toList =
      (write (.string k)).toList ++ ':' :: ((write x).toList ++ ',' :: (writeMembers (m :: ms)).toList) := by
  simp [writeMembers, write]

mutual

private theorem val_run : ∀ (v : Value) (b : Nat) (fs : List Frame) (r : Option Value), v.Valid → v.depth ≤ b →
    ∃ st₁, run ⟨b, fs, r, .value⟩ (write v).toList = some st₁ ∧ Lands ⟨b, fs, r, .value⟩ v st₁
  | .null, _, _, _, _, _ => ⟨_, run_word _ rfl .null, lands_deliver _ _⟩
  | .boolean true, _, _, _, _, _ => ⟨_, run_word _ rfl .true, lands_deliver _ _⟩
  | .boolean false, _, _, _, _, _ => ⟨_, run_word _ rfl .false, lands_deliver _ _⟩
  | .integer z, _, _, _, _, _ => num_run _ rfl (.inl ⟨z, rfl⟩) (tokRun_int z)
  | .decimal d, _, _, _, _, _ => num_run _ rfl (.inr ⟨d, rfl⟩) (tokRun_dec d)
  | .string s, _, _, _, _, _ => ⟨_, str_run _ rfl s, lands_deliver _ _⟩
  | .array ⟨items⟩, b, fs, r, hv, hd => by
    refine ⟨deliver ⟨b, fs, r, .value⟩ (.array ⟨items⟩), ?_, lands_deliver _ _⟩
    simp only [Value.depth] at hd
    have hlt : 0 < b := by omega
    have e1 : b - 1 + 1 = b := by omega
    rw [write_array, run_cons]
    simp only [step, stepValue, startValue, openFrame, hlt, ite_true, Option.bind_some,
      show ('[' : Char) ≠ ']' by decide, show ('[' : Char) ≠ 'n' by decide, show ('[' : Char) ≠ 't' by decide,
      show ('[' : Char) ≠ 'f' by decide, show ('[' : Char) ≠ '"' by decide, ite_false]
    cases items with
    | nil => simp [writeItems, run_cons, step, stepValue, closeArray, e1, deliver_mk b fs r .value .after]
    | cons x xs =>
      rw [items_run (x :: xs) (b - 1) fs r [] (by simp) (fun y hy => ⟨valid_items hv y hy, by
        have := depth_items hy
        omega⟩), e1]
      simp [deliver_mk b fs r .value .after]
  | .table ⟨ms⟩, b, fs, r, hv, hd => by
    refine ⟨deliver ⟨b, fs, r, .value⟩ (.table ⟨ms⟩), ?_, lands_deliver _ _⟩
    simp only [Value.depth] at hd
    simp only [Value.Valid, Value.isValid, Bool.and_eq_true] at hv
    have hlt : 0 < b := by omega
    have e1 : b - 1 + 1 = b := by omega
    rw [write_table, run_cons]
    simp only [step, stepValue, startValue, openFrame, hlt, ite_true, Option.bind_some,
      show ('{' : Char) ≠ ']' by decide, show ('{' : Char) ≠ 'n' by decide, show ('{' : Char) ≠ 't' by decide,
      show ('{' : Char) ≠ 'f' by decide, show ('{' : Char) ≠ '"' by decide, show ('{' : Char) ≠ '[' by decide,
      ite_false]
    cases ms with
    | nil =>
      simp [writeMembers, run_cons, step, stepKey, closeTable, e1, deliver_mk b fs r .value .after,
        deliver_mk b fs r .key .after]
    | cons m ms =>
      rw [members_run (m :: ms) (b - 1) fs r [] none (by simp) (fun y hy => ⟨valid_members hv.2 y hy, by
        have := depth_members hy
        omega⟩) hv.1, e1]
      simp [deliver_mk b fs r .value .after]

private theorem items_run : ∀ (xs : List Value) (b : Nat) (fs : List Frame) (r : Option Value) (acc : List Value),
    xs ≠ [] → (∀ x ∈ xs, x.Valid ∧ x.depth ≤ b) →
    run ⟨b, .array acc :: fs, r, .value⟩ ((writeItems xs).toList ++ [']']) =
      some (deliver ⟨b + 1, fs, r, .after⟩ (.array ⟨acc.reverse ++ xs⟩))
  | [], _, _, _, _, h, _ => absurd rfl h
  | [x], b, fs, r, acc, _, h => by
    obtain ⟨st₁, h₁, -, h₂⟩ := val_run x b (.array acc :: fs) r (h x (by simp)).1 (h x (by simp)).2
    rw [write_item1, run_append, h₁, Option.bind_some, run_cons, h₂ ']' (by decide)]
    simp [stepAfter, closeArray]
  | x :: y :: xs, b, fs, r, acc, _, h => by
    obtain ⟨st₁, h₁, -, h₂⟩ := val_run x b (.array acc :: fs) r (h x (by simp)).1 (h x (by simp)).2
    rw [write_items, List.append_assoc, run_append, h₁, Option.bind_some, List.cons_append, run_cons,
      h₂ ',' (by decide)]
    simp only [deliver_arr, stepAfter, ite_true, Option.bind_some]
    rw [items_run (y :: xs) b fs r (x :: acc) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp

private theorem members_run : ∀ (ms : List (String × Value)) (b : Nat) (fs : List Frame) (r : Option Value)
    (acc : List (String × Value)) (key : Option String),
    ms ≠ [] → (∀ m ∈ ms, m.2.Valid ∧ m.2.depth ≤ b) → Fresh key (ms.map (·.1)) = true →
    run ⟨b, .table acc key :: fs, r, .key⟩ ((writeMembers ms).toList ++ ['}']) =
      some (deliver ⟨b + 1, fs, r, .after⟩ (.table ⟨acc.reverse ++ ms⟩))
  | [], _, _, _, _, _, h, _, _ => absurd rfl h
  | [(k, x)], b, fs, r, acc, key, _, h, hk => by
    obtain ⟨ho, -⟩ := fresh_cons hk acc fs
    obtain ⟨st₁, h₁, -, h₂⟩ := val_run x b (.table acc (some k) :: fs) r (h (k, x) (by simp)).1
      (h (k, x) (by simp)).2
    rw [write_member1, List.append_assoc, run_append, key_run b fs r acc key k ho, Option.bind_some,
      List.cons_append, run_cons]
    simp only [step, stepColon, ite_true, Option.bind_some]
    rw [run_append, h₁, Option.bind_some, run_cons, h₂ '}' (by decide)]
    simp [stepAfter, closeTable]
  | (k, x) :: m :: ms, b, fs, r, acc, key, _, h, hk => by
    obtain ⟨ho, hk'⟩ := fresh_cons hk acc fs
    obtain ⟨st₁, h₁, -, h₂⟩ := val_run x b (.table acc (some k) :: fs) r (h (k, x) (by simp)).1
      (h (k, x) (by simp)).2
    rw [write_members, List.append_assoc, run_append, key_run b fs r acc key k ho, Option.bind_some,
      List.cons_append, run_cons]
    simp only [step, stepColon, ite_true, Option.bind_some]
    rw [List.append_assoc, run_append, h₁, Option.bind_some, List.cons_append, run_cons, h₂ ',' (by decide)]
    simp only [deliver_tab, stepAfter, ite_true, Option.bind_some, Option.getD_some]
    rw [members_run (m :: ms) b fs r ((k, x) :: acc) (some k) (by simp)
      (fun z hz => h z (List.mem_cons_of_mem _ hz)) hk']
    simp

end

private theorem finish_write {d : Nat} {v : Value} (hv : v.Valid) (hd : v.depth ≤ d) :
    ∃ st, run (start d) (write v).toList = some st ∧ finish st = some v := by
  obtain ⟨st₁, h₁, h₂, -⟩ := val_run v d [] none hv hd
  exact ⟨st₁, h₁, by simp [finish, h₂, done, deliver]⟩

private def itemLead : List Value → List Char
  | [] => ['[']
  | v :: vs => itemLead vs ++ (write v).toList ++ [',']

private def memberLead : List (String × Value) → List Char
  | [] => ['{']
  | m :: ms => memberLead ms ++ (write (.string m.1)).toList ++ ':' :: (write m.2).toList ++ [',']

private def lead : List Frame → List Char
  | [] => []
  | .array items :: fs => lead fs ++ itemLead items
  | .table ms key :: fs => lead fs ++ memberLead ms ++ (write (.string (key.getD ""))).toList ++ [':']

private def escPart : Escape → List Char
  | .none => []
  | .backslash => ['\\']
  | .unicode n code => '\\' :: 'u' :: hexDigits n code

private def ItemsOk (b n : Nat) (items : List Value) : Prop := ∀ x ∈ items, x.Valid ∧ x.depth + n + 1 ≤ b

private def MembersOk (b n : Nat) (ms : List (String × Value)) : Prop :=
  (∀ m ∈ ms, m.2.Valid ∧ m.2.depth + n + 1 ≤ b) ∧ keysIncrease (ms.reverse.map (·.1)) = true

private def Above (ms : List (String × Value)) (k : String) : Prop := ∀ m ∈ ms.head?, m.1 < k

private def Outer (b : Nat) : List Frame → Prop
  | [] => True
  | .array items :: fs => Outer b fs ∧ fs.length < b ∧ ItemsOk b fs.length items
  | .table ms key :: fs => Outer b fs ∧ fs.length < b ∧ MembersOk b fs.length ms ∧ ∃ k, key = some k ∧ Above ms k

private def Mant (M : List Char) : Prop :=
  M = ['0'] ∨ (M ≠ [] ∧ (∀ x ∈ M, x.isDigit = true) ∧ M.getLast? ≠ some '0')

private def NumOk (n : Num) : Prop :=
  ∃ neg : Bool, match n.phase with
  | .minus => neg = true ∧ n.token.reverse = ['-']
  | .zero => n.token.reverse = sign neg ++ ['0']
  | .whole => ∃ P, Lead P ∧ n.token.reverse = sign neg ++ P ∧ n.whole = P.length
  | .pointZero => n.token.reverse = sign neg ++ ['0', '.']
  | .point => ∃ P, Lead P ∧ P.length ≤ 16 ∧ n.token.reverse = sign neg ++ P ++ ['.'] ∧ n.whole = P.length
  | .zeros => 1 ≤ n.zeros ∧ n.zeros ≤ 3 ∧ n.token.reverse = sign neg ++ ['0', '.'] ++ Decimal.zeros n.zeros
  | .small => ∃ k D, k ≤ 3 ∧ Lead D ∧ n.token.reverse = sign neg ++ ['0', '.'] ++ Decimal.zeros k ++ D ∧
      n.lastZero = decide (D.getLast? = some '0')
  | .fraction => ∃ P F, Lead P ∧ P.length ≤ 16 ∧ F ≠ [] ∧ (∀ c ∈ F, c.isDigit = true) ∧
      n.token.reverse = sign neg ++ P ++ '.' :: F ∧ n.whole = P.length ∧ n.frac = F.length ∧
      n.lastZero = decide (F.getLast? = some '0')
  | .exponent => ∃ c M, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧ n.token.reverse = sign neg ++ c :: '.' :: M ++ ['e']
  | .expMinus => ∃ c M, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧
      n.token.reverse = sign neg ++ c :: '.' :: M ++ ['e', '-']
  | .power => ∃ c M E, ∃ minus : Bool, c.isDigit = true ∧ c ≠ '0' ∧ Mant M ∧ Lead E ∧
      n.token.reverse = sign neg ++ c :: '.' :: M ++ 'e' :: (sign minus ++ E)

private def EscOk : Escape → Order → Prop
  | .none, _ => True
  | .backslash, o => floor o ≤ 0x2029
  | .unicode n code, o => n ≤ 3 ∧ ∃ x, uCode x = true ∧ floor o ≤ x ∧ x / 16 ^ (4 - n) = code

private def Inv (B : Nat) (cs : List Char) (st : State) : Prop :=
  st.budget + st.frames.length = B ∧
  match st.mode, st.frames with
  | .value, fs => cs = lead fs ∧ Outer B fs
  | .literal w k, fs => cs = lead fs ++ w.chars.take k ∧ 0 < k ∧ k < w.chars.length ∧ Outer B fs
  | .number n, fs => cs = lead fs ++ n.token.reverse ∧ NumOk n ∧ Outer B fs
  | .string false held e o, fs =>
      cs = lead fs ++ '"' :: (escText held.reverse ++ escPart e) ∧ o = .free ∧ EscOk e o ∧ Outer B fs
  | .string true held e o, .table ms key :: fs =>
      cs = lead fs ++ memberLead ms ++ '"' :: (escText held.reverse ++ escPart e) ∧
      orun (keyOrder (.table ms key :: fs)) held.reverse = some o ∧ EscOk e o ∧ Outer B fs ∧
      fs.length < B ∧ MembersOk B fs.length ms ∧ key = ms.head?.map (·.1)
  | .key, .table ms key :: fs => cs = lead fs ++ memberLead ms ∧ Outer B fs ∧ fs.length < B ∧
      MembersOk B fs.length ms ∧ key = ms.head?.map (·.1)
  | .colon, .table ms key :: fs => ∃ k, key = some k ∧ cs = lead fs ++ memberLead ms ++ (write (.string k)).toList ∧
      Outer B fs ∧ fs.length < B ∧ MembersOk B fs.length ms ∧ Above ms k
  | .after, [] => ∃ v, st.result = some v ∧ cs = (write v).toList ∧ v.Valid ∧ v.depth ≤ B
  | .after, .array (v :: items) :: fs => cs = lead fs ++ itemLead items ++ (write v).toList ∧ Outer B fs ∧
      fs.length < B ∧ ItemsOk B fs.length (v :: items)
  | .after, .table ((k, v) :: ms) key :: fs =>
      cs = lead fs ++ memberLead ms ++ (write (.string k)).toList ++ ':' :: (write v).toList ∧ Outer B fs ∧
      fs.length < B ∧ MembersOk B fs.length ((k, v) :: ms) ∧ key = some k
  | _, _ => False

private theorem outer_length : ∀ {b : Nat} {fs : List Frame}, Outer b fs → fs.length ≤ b
  | _, [], _ => Nat.zero_le _
  | _, .array _ :: _, h => h.2.1
  | _, .table _ _ :: _, h => h.2.1

private theorem from_snoc : ∀ (p : String) (l : List String) (k : String),
    keysIncreaseFrom p (l ++ [k]) = true ↔ keysIncreaseFrom p l = true ∧ l.getLast?.getD p < k
  | p, [], k => by simp [keysIncreaseFrom]
  | p, x :: l, k => by
    simp only [List.cons_append, keysIncreaseFrom, Bool.and_eq_true, decide_eq_true_eq, from_snoc x l k,
      List.getLast?_cons, Option.getD_some, and_assoc]

private theorem keys_snoc (l : List String) (k : String) :
    keysIncrease (l ++ [k]) = true ↔ keysIncrease l = true ∧ ∀ x ∈ l.getLast?, x < k := by
  cases l with
  | nil => simp [keysIncrease, keysIncreaseFrom]
  | cons x l =>
    simp only [List.cons_append, keysIncrease, from_snoc, List.getLast?_cons, Option.mem_def, Option.some.injEq,
      forall_eq']

private theorem asc_cons {ms : List (String × Value)} {k : String} (v : Value)
    (h : keysIncrease (ms.reverse.map (·.1)) = true) (ha : Above ms k) :
    keysIncrease (((k, v) :: ms).reverse.map (·.1)) = true := by
  rw [List.reverse_cons, List.map_append, List.map_singleton, keys_snoc]
  refine ⟨h, fun x hx => ?_⟩
  rw [List.map_reverse, List.getLast?_reverse, List.head?_map] at hx
  cases hm : ms.head? with
  | none => rw [hm] at hx; cases hx
  | some m =>
    rw [hm] at hx
    cases hx
    exact ha m hm

private theorem itemsValid_of : ∀ {l : List Value}, (∀ x ∈ l, x.Valid) → itemsValid l = true
  | [], _ => rfl
  | x :: l, h => by
    simp only [itemsValid, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, itemsValid_of fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem itemsDepth_le {k : Nat} : ∀ {l : List Value}, (∀ x ∈ l, x.depth ≤ k) → itemsDepth l ≤ k
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    simp only [itemsDepth]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self, itemsDepth_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem membersValid_of : ∀ {l : List (String × Value)}, (∀ m ∈ l, m.2.Valid) → membersValid l = true
  | [], _ => rfl
  | (_, x) :: l, h => by
    simp only [membersValid, Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self, membersValid_of fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem membersDepth_le {k : Nat} : ∀ {l : List (String × Value)}, (∀ m ∈ l, m.2.depth ≤ k) →
    membersDepth l ≤ k
  | [], _ => Nat.zero_le _
  | (_, x) :: l, h => by
    simp only [membersDepth]
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self, membersDepth_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem items_snoc' (v : Value) : ∀ (a : Value) (l : List Value),
    (writeItems (a :: (l ++ [v]))).toList = (writeItems (a :: l)).toList ++ ',' :: (write v).toList
  | a, [] => by simp [writeItems]
  | a, b :: l => by
    rw [List.cons_append, write_items, write_items, items_snoc' v b l]
    simp

private theorem items_snoc {l : List Value} (h : l ≠ []) (v : Value) :
    (writeItems (l ++ [v])).toList = (writeItems l).toList ++ ',' :: (write v).toList := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.cons_append]
  exact items_snoc' v a l

private theorem members_snoc' (k : String) (v : Value) : ∀ (m : String × Value) (l : List (String × Value)),
    (writeMembers (m :: (l ++ [(k, v)]))).toList =
      (writeMembers (m :: l)).toList ++ ',' :: ((write (.string k)).toList ++ ':' :: (write v).toList)
  | (a, x), [] => by simp [writeMembers, write]
  | (a, x), m :: l => by
    rw [List.cons_append, write_members, write_members, members_snoc' k v m l]
    simp

private theorem members_snoc {l : List (String × Value)} (h : l ≠ []) (k : String) (v : Value) :
    (writeMembers (l ++ [(k, v)])).toList =
      (writeMembers l).toList ++ ',' :: ((write (.string k)).toList ++ ':' :: (write v).toList) := by
  obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.cons_append]
  exact members_snoc' k v m l

private theorem itemLead_write : ∀ (items : List Value) (v : Value),
    itemLead items ++ (write v).toList = '[' :: (writeItems (v :: items).reverse).toList
  | [], v => by simp [itemLead, writeItems]
  | u :: us, v => by
    have e : itemLead (u :: us) ++ (write v).toList =
        (itemLead us ++ (write u).toList) ++ (',' :: (write v).toList) := by
      simp [itemLead]
    rw [e, itemLead_write us u, show (v :: u :: us).reverse = (u :: us).reverse ++ [v] from List.reverse_cons,
      items_snoc (by simp) v]
    simp

private theorem memberLead_write : ∀ (ms : List (String × Value)) (k : String) (v : Value),
    memberLead ms ++ (write (.string k)).toList ++ ':' :: (write v).toList =
      '{' :: (writeMembers ((k, v) :: ms).reverse).toList
  | [], k, v => by simp [memberLead, write_member1]
  | (a, u) :: us, k, v => by
    have e : memberLead ((a, u) :: us) ++ (write (.string k)).toList ++ ':' :: (write v).toList =
        (memberLead us ++ (write (.string a)).toList ++ ':' :: (write u).toList) ++
          (',' :: ((write (.string k)).toList ++ ':' :: (write v).toList)) := by
      simp [memberLead]
    rw [e, memberLead_write us a u,
      show ((k, v) :: (a, u) :: us).reverse = ((a, u) :: us).reverse ++ [(k, v)] from List.reverse_cons,
      members_snoc (by simp) k v]
    simp

private theorem write_closeArray (v : Value) (items : List Value) :
    (write (.array (v :: items).reverse.toArray)).toList = itemLead items ++ (write v).toList ++ [']'] := by
  rw [itemLead_write]
  exact write_array _

private theorem write_closeTable (k : String) (v : Value) (ms : List (String × Value)) :
    (write (.table ((k, v) :: ms).reverse.toArray)).toList =
      memberLead ms ++ (write (.string k)).toList ++ ':' :: (write v).toList ++ ['}'] := by
  rw [memberLead_write]
  exact write_table _

private theorem inv_deliver {B b : Nat} {fs : List Frame} {r : Option Value} {m : Mode} {v : Value}
    {cs : List Char} (hB : b + fs.length = B) (ht : cs = lead fs ++ (write v).toList) (ho : Outer B fs)
    (hv : v.Valid) (hd : v.depth + fs.length ≤ B) : Inv B cs (deliver ⟨b, fs, r, m⟩ v) := by
  subst ht
  cases fs with
  | nil =>
    simp only [deliver_top, Inv]
    exact ⟨hB, v, rfl, by simp [lead], hv, by simpa using hd⟩
  | cons f fs =>
    cases f with
    | array items =>
      obtain ⟨ho, hlt, hi⟩ := ho
      simp only [deliver_arr, Inv]
      refine ⟨hB, by simp [lead], ho, hlt, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hv, by simp at hd; omega⟩
      · exact hi x hx
    | table ms key =>
      obtain ⟨ho, hlt, hm, k, rfl, ha⟩ := ho
      simp only [deliver_tab, Inv, Option.getD_some]
      refine ⟨hB, by simp [lead], ho, hlt, ⟨fun x hx => ?_, asc_cons v hm.2 ha⟩, trivial⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hv, by simp at hd; omega⟩
      · exact hm.1 x hx

private theorem numOk_step {n n' : Num} {c : Char} (h : numStep n c = .next n') (hn : NumOk n) : NumOk n' := by
  obtain ⟨neg, hn⟩ := hn
  unfold numStep at h
  split at h
  · cases h
  cases hp : n.phase <;> simp only [hp] at h hn
  case minus =>
    obtain ⟨rfl, ht⟩ := hn
    split at h
    · cases h
      rename_i h0
      exact ⟨true, by simp [ht, h0, sign]⟩
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨true, [c], ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [ht, sign], rfl⟩
      · cases h
  case zero =>
    split at h
    · cases h
      rename_i h0
      exact ⟨neg, by simp [hn, h0]⟩
    · cases h
  case whole =>
    obtain ⟨P, hP, ht, hw⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, P ++ [c], lead_append hP (by simp [hd]), by simp [ht], by simp [hw]⟩
    · split at h
      · split at h
        · cases h
          rename_i h0 hw16
          exact ⟨neg, P, hP, by omega, by simp [ht, h0], hw⟩
        · cases h
      · cases h
  case pointZero =>
    split at h
    · cases h
      rename_i h0
      exact ⟨neg, by simp, by simp, by simp [hn, h0, Decimal.zeros]⟩
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨neg, 0, [c], by simp, ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [hn, Decimal.zeros],
          by simp [h0]⟩
      · cases h
  case point =>
    obtain ⟨P, hP, hl, ht, hw⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, P, [c], hP, hl, by simp, by simp [hd], by simp [ht], hw, rfl, by simp⟩
    · cases h
  case zeros =>
    obtain ⟨h1, h3, ht⟩ := hn
    split at h
    · split at h
      · cases h
        rename_i h0 hz
        refine ⟨neg, by simp, by simp; omega, ?_⟩
        simp [ht, h0, Decimal.zeros, List.replicate_succ']
      · cases h
    · split at h
      · cases h
        rename_i h0 hd
        exact ⟨neg, n.zeros, [c], h3, ⟨by simp, by simp [hd], by simpa using h0⟩, by simp [ht], by simp [h0]⟩
      · cases h
  case small =>
    obtain ⟨k, D, hk, hD, ht, hz⟩ := hn
    split at h
    · cases h
      rename_i hd
      exact ⟨neg, k, D ++ [c], hk, lead_append hD (by simp [hd]), by simp [ht], by simp⟩
    · cases h
  case fraction =>
    obtain ⟨P, F, hP, hl, hF, hFd, ht, hw, hfr, hz⟩ := hn
    split at h
    · cases h
      rename_i hd
      refine ⟨neg, P, F ++ [c], hP, hl, by simp, fun x hx => ?_, by simp [ht], hw, by simp [hfr], by simp⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hFd x hx
      · simp at hx
        rw [hx]
        exact hd
    · split at h
      · split at h
        · cases h
          rename_i _ he hc
          obtain ⟨hw1, hzf⟩ := hc
          have hP1 : P.length = 1 := by omega
          obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hP1
          refine ⟨neg, p, F, hP.2.1 p (by simp), by simpa using hP.2.2, ?_, by simp [ht, he]⟩
          rw [hz, hfr] at hzf
          by_cases hl0 : F.getLast? = some '0'
          · left
            simp only [hl0, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hzf
            obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hzf
            simp at hl0
            rw [hl0]
          · exact .inr ⟨hF, hFd, hl0⟩
        · cases h
      · cases h
  case exponent =>
    obtain ⟨d, M, hd, hd0, hM, ht⟩ := hn
    split at h
    · cases h
      rename_i hm
      exact ⟨neg, d, M, hd, hd0, hM, by simp [ht, hm]⟩
    · split at h
      · cases h
        rename_i _ hc
        exact ⟨neg, d, M, [c], false, hd, hd0, hM, ⟨by simp, by simp [hc.1], by simpa using hc.2⟩,
          by simp [ht, sign]⟩
      · cases h
  case expMinus =>
    obtain ⟨d, M, hd, hd0, hM, ht⟩ := hn
    split at h
    · cases h
      rename_i hc
      exact ⟨neg, d, M, [c], true, hd, hd0, hM, ⟨by simp, by simp [hc.1], by simpa using hc.2⟩, by simp [ht, sign]⟩
    · cases h
  case power =>
    obtain ⟨d, M, E, minus, hd, hd0, hM, hE, ht⟩ := hn
    split at h
    · cases h
      rename_i hc
      exact ⟨neg, d, M, E ++ [c], minus, hd, hd0, hM, lead_append hE (by simp [hc]), by simp [ht]⟩
    · cases h

private theorem toList_word (w : Scan.Word) : (write w.value).toList = w.chars := by
  cases w <;> rfl

private theorem numFinal_write {n : Num} {v : Value} (h : numFinal n = some v) :
    (write v).toList = n.token.reverse := by
  unfold numFinal at h
  split at h
  · split at h
    · rename_i he
      cases h
      rwa [← Value.render_eq_write]
    · cases h
  · cases h

private theorem write_scalar {v : Value} {c : Char} {t : List Char} (hw : (write v).toList = c :: t)
    (hc : c = '-' ∨ c.isDigit = true) : v.Valid ∧ v.depth = 0 := by
  cases v with
  | array a =>
    obtain ⟨items⟩ := a
    rw [write_array] at hw
    cases hw
    exact absurd hc (by decide)
  | table a =>
    obtain ⟨ms⟩ := a
    rw [write_table] at hw
    cases hw
    exact absurd hc (by decide)
  | _ => exact ⟨rfl, rfl⟩

private theorem numOk_head {n : Num} (hn : NumOk n) :
    ∃ c t, n.token.reverse = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
  obtain ⟨neg, hn⟩ := hn
  have key : ∀ (d : Char) (t : List Char), d.isDigit = true → n.token.reverse = sign neg ++ d :: t →
      ∃ c t, n.token.reverse = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
    intro d t hd ht
    cases neg
    · exact ⟨d, t, ht, .inr hd⟩
    · exact ⟨'-', d :: t, ht, .inl rfl⟩
  have lead_cons : ∀ {P : List Char}, Lead P → ∃ d t, P = d :: t ∧ d.isDigit = true := fun hP => by
    obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hP.1
    exact ⟨d, t, rfl, hP.2.1 d List.mem_cons_self⟩
  cases hp : n.phase <;> simp only [hp] at hn
  case minus => exact ⟨'-', [], hn.2, .inl rfl⟩
  case zero => exact key '0' [] rfl hn
  case whole =>
    obtain ⟨P, hP, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d t hd ht
  case pointZero => exact key '0' ['.'] rfl hn
  case point =>
    obtain ⟨P, hP, -, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d (t ++ ['.']) hd (by rw [ht]; simp)
  case zeros => exact key '0' ('.' :: Decimal.zeros n.zeros) rfl (by rw [hn.2.2]; simp)
  case small =>
    obtain ⟨k, D, -, -, ht, -⟩ := hn
    exact key '0' ('.' :: (Decimal.zeros k ++ D)) rfl (by rw [ht]; simp)
  case fraction =>
    obtain ⟨P, F, hP, -, -, -, ht, -⟩ := hn
    obtain ⟨d, t, rfl, hd⟩ := lead_cons hP
    exact key d (t ++ '.' :: F) hd (by rw [ht]; simp)
  case exponent =>
    obtain ⟨d, M, hd, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ ['e']) hd (by rw [ht]; simp)
  case expMinus =>
    obtain ⟨d, M, hd, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ ['e', '-']) hd (by rw [ht]; simp)
  case power =>
    obtain ⟨d, M, E, minus, hd, -, -, -, ht⟩ := hn
    exact key d ('.' :: M ++ 'e' :: (sign minus ++ E)) hd (by rw [ht]; simp)

private theorem num_value {n : Num} {v : Value} (hn : NumOk n) (h : numFinal n = some v) :
    (write v).toList = n.token.reverse ∧ v.Valid ∧ v.depth = 0 := by
  have hw := numFinal_write h
  obtain ⟨c, t, ht, hc⟩ := numOk_head hn
  exact ⟨hw, write_scalar (hw.trans ht) hc⟩

private theorem numStart_ok {c : Char} {n : Num} (h : numStart c = some n) : NumOk n ∧ n.token.reverse = [c] := by
  rcases numStart_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, h0, rfl⟩
  · exact ⟨⟨true, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨false, rfl⟩, rfl⟩
  · exact ⟨⟨false, [c], ⟨by simp, by simp [hd], by simpa using h0⟩, rfl, rfl⟩, rfl⟩

private theorem startValue_cases {st st' : State} {c : Char} (h : startValue st c = some st') :
    (∃ w : Scan.Word, w.chars.head? = some c ∧ st' = { st with mode := .literal w 1 }) ∨
    (c = '"' ∧ st' = { st with mode := .string false [] .none .free }) ∨
    (c = '[' ∧ 0 < st.budget ∧
      st' = { st with budget := st.budget - 1, frames := .array [] :: st.frames, mode := .value }) ∨
    (c = '{' ∧ 0 < st.budget ∧
      st' = { st with budget := st.budget - 1, frames := .table [] none :: st.frames, mode := .key }) ∨
    (∃ n, numStart c = some n ∧ st' = { st with mode := .number n }) := by
  unfold startValue at h
  by_cases h1 : c = 'n'
  · subst h1
    rw [ite_eq_left rfl] at h
    cases h
    exact .inl ⟨.null, rfl, rfl⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : c = 't'
  · subst h2
    rw [ite_eq_left rfl] at h
    cases h
    exact .inl ⟨.true, rfl, rfl⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : c = 'f'
  · subst h3
    rw [ite_eq_left rfl] at h
    cases h
    exact .inl ⟨.false, rfl, rfl⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : c = '"'
  · subst h4
    rw [ite_eq_left rfl] at h
    cases h
    exact .inr (.inl ⟨rfl, rfl⟩)
  rw [ite_eq_right h4] at h
  by_cases h5 : c = '['
  · subst h5
    rw [ite_eq_left rfl] at h
    unfold openFrame at h
    split at h
    · rename_i hlt
      cases h
      exact .inr (.inr (.inl ⟨rfl, hlt, rfl⟩))
    · cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : c = '{'
  · subst h6
    rw [ite_eq_left rfl] at h
    unfold openFrame at h
    split at h
    · rename_i hlt
      cases h
      exact .inr (.inr (.inr (.inl ⟨rfl, hlt, rfl⟩)))
    · cases h
  rw [ite_eq_right h6] at h
  refine .inr (.inr (.inr (.inr ?_)))
  by_cases h7 : c = '-'
  · subst h7
    rw [ite_eq_left rfl] at h
    cases h
    exact ⟨⟨['-'], .minus, 0, 0, 0, false⟩, rfl, rfl⟩
  rw [ite_eq_right h7] at h
  by_cases h8 : c = '0'
  · subst h8
    rw [ite_eq_left rfl] at h
    cases h
    exact ⟨⟨['0'], .zero, 1, 0, 0, true⟩, rfl, rfl⟩
  rw [ite_eq_right h8] at h
  by_cases h9 : c.isDigit = true
  · rw [ite_eq_left h9] at h
    cases h
    exact ⟨⟨[c], .whole, 1, 0, 0, false⟩, by simp [numStart, h7, h8, h9], by simp [startNumber, h8]⟩
  · rw [ite_eq_right h9] at h
    cases h

private theorem orun_snoc (o : Order) (xs : List Char) (c : Char) :
    orun o (xs ++ [c]) = (orun o xs).bind (·.next c) := by
  simp [orun, List.foldlM_append]

private theorem lowerHex_spec {c : Char} {h : Nat} (hh : lowerHex? c = some h) : h < 16 ∧ hexChar h = c := by
  unfold lowerHex? at hh
  split at hh
  · rename_i hc
    cases hh
    have h1 : 48 ≤ c.toNat := hc.1
    have h2 : c.toNat ≤ 57 := hc.2
    refine ⟨by omega, ?_⟩
    simp only [hexChar, show c.toNat - 48 < 10 by omega, ite_true, show 48 + (c.toNat - 48) = c.toNat by omega,
      Char.ofNat_toNat]
  · split at hh
    · rename_i _ hc
      cases hh
      have h1 : 97 ≤ c.toNat := hc.1
      have h2 : c.toNat ≤ 102 := hc.2
      refine ⟨by omega, ?_⟩
      simp only [hexChar, show ¬ c.toNat - 87 < 10 by omega, ite_false,
        show 87 + (c.toNat - 87) = c.toNat by omega, Char.ofNat_toNat]
    · cases hh

private theorem uAny_spec {lo hi : Nat} (h : uAny lo hi = true) : ∃ x, lo ≤ x ∧ x ≤ hi ∧ uCode x = true := by
  simp only [uAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨lo, Nat.le_refl _, h.2, by simp [uCode]; omega⟩
  · exact ⟨11, h.1, h.2, rfl⟩
  · by_cases hl : lo ≤ 14
    · exact ⟨14, hl, h.2.1, rfl⟩
    · exact ⟨lo, Nat.le_refl _, h.2.2, by simp [uCode]; omega⟩
  · by_cases hl : lo ≤ 127
    · exact ⟨127, hl, h.2.1, rfl⟩
    · exact ⟨lo, Nat.le_refl _, h.2.2, by simp [uCode]; omega⟩
  · exact ⟨0x2028, h.1, h.2, rfl⟩
  · exact ⟨0x2029, h.1, h.2, rfl⟩

private theorem body_step {st st' : State} {key : Bool} {held : List Char} {e : Escape} {o K : Order} {c : Char}
    (hs : stepString st key held e o c = some st') (hK : orun K held.reverse = some o) (he : EscOk e o)
    (hq : ¬(e = .none ∧ c = '"')) :
    ∃ held' e' o', st' = { st with mode := .string key held' e' o' } ∧
      escText held'.reverse ++ escPart e' = escText held.reverse ++ escPart e ++ [c] ∧
      orun K held'.reverse = some o' ∧ EscOk e' o' := by
  have add : ∀ {d : Char} {o' : Order}, o.next d = some o' → orun K (d :: held).reverse = some o' := fun hd => by
    rw [List.reverse_cons, orun_snoc, hK, Option.bind_some, hd]
  cases e with
  | none =>
    have hc : c ≠ '"' := fun h => hq ⟨rfl, h⟩
    simp only [stepString, hc, ite_false] at hs
    by_cases hb : c = '\\'
    · subst hb
      rw [ite_eq_left rfl] at hs
      split at hs
      · rename_i hf
        cases hs
        exact ⟨held, .backslash, o, rfl, by simp [escPart], hK, hf⟩
      · cases hs
    · rw [ite_eq_right hb] at hs
      split at hs
      · rename_i hr
        simp only [addChar] at hs
        cases hn : o.next c with
        | none => rw [hn] at hs; cases hs
        | some o' =>
          rw [hn] at hs
          cases hs
          exact ⟨c :: held, .none, o', rfl, by simp [escPart, escText_append, escText_cons, escText_nil, raw_escape hr],
            add hn, trivial⟩
      · cases hs
  | backslash =>
    simp only [stepString] at hs
    by_cases hu : c = 'u'
    · subst hu
      rw [ite_eq_left rfl] at hs
      cases hs
      exact ⟨held, .unicode 0 0, o, rfl, by simp [escPart, hexDigits], hK, by decide, 0x2029, rfl, he, rfl⟩
    · rw [ite_eq_right hu] at hs
      cases hx : short? c with
      | none => rw [hx] at hs; cases hs
      | some d =>
        rw [hx] at hs
        simp only [addChar] at hs
        cases hn : o.next d with
        | none => rw [hn] at hs; cases hs
        | some o' =>
          rw [hn] at hs
          cases hs
          exact ⟨d :: held, .none, o', rfl,
            by simp [escPart, escText_append, escText_cons, escText_nil, short_escape hx], add hn, trivial⟩
  | unicode n code =>
    simp only [stepString] at hs
    cases hx : lowerHex? c with
    | none => rw [hx] at hs; cases hs
    | some h =>
      rw [hx] at hs
      simp only at hs
      obtain ⟨hh, hc⟩ := lowerHex_spec hx
      have hd : hexDigits (n + 1) (code * 16 + h) = hexDigits n code ++ [c] := by
        simp only [hexDigits]
        rw [show (code * 16 + h) / 16 = code by omega, show (code * 16 + h) % 16 = h by omega, hc]
      by_cases h3 : n = 3
      · subst h3
        rw [ite_eq_left rfl] at hs
        split at hs
        · rename_i hu
          simp only [addChar] at hs
          cases hn : o.next (Char.ofNat (code * 16 + h)) with
          | none => rw [hn] at hs; cases hs
          | some o' =>
            rw [hn] at hs
            cases hs
            refine ⟨_ :: held, .none, o', rfl, ?_, add hn, trivial⟩
            simp [escPart, escText_append, escText_cons, escText_nil, uCode_escape hu, hd]
        · cases hs
      · rw [ite_eq_right h3] at hs
        split at hs
        · rename_i hu
          cases hs
          obtain ⟨x, hx1, hx2, hxu⟩ := uAny_spec hu
          have hp : 0 < 16 ^ (3 - n) := Nat.pow_pos (by decide)
          refine ⟨held, .unicode (n + 1) (code * 16 + h), o, rfl, by simp [escPart, hd], hK,
            ⟨by have := he.1; omega, x, hxu, Nat.le_trans (Nat.le_max_right _ _) hx1, ?_⟩⟩
          rw [show 4 - (n + 1) = 3 - n by omega]
          apply Nat.div_eq_of_lt_le (Nat.le_trans (Nat.le_max_left _ _) hx1)
          have : 0 < (code * 16 + h + 1) * 16 ^ (3 - n) := Nat.mul_pos (by omega) hp
          omega
        · cases hs

private theorem above_of_orun {ms : List (String × Value)} {k : Option String} {fs : List Frame} {l : List Char}
    (hk : k = ms.head?.map (·.1)) (hK : orun (keyOrder (.table ms k :: fs)) l = some .free) :
    Above ms (String.ofList l) := by
  intro m hm
  cases ms with
  | nil => cases hm
  | cons m' ms =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
    subst hm
    subst hk
    simp only [keyOrder] at hK
    rcases orun_spec hK with ⟨-, hlt⟩ | ⟨r, hr, -⟩
    · exact String.toList_lt_toList_iff.mp (by rwa [String.toList_ofList])
    · cases hr

private theorem inv_after {B : Nat} {cs : List Char} {st st' : State} {c : Char} (h : Inv B cs st)
    (hm : st.mode = .after) (hs : stepAfter st c = some st') : Inv B (cs ++ [c]) st' := by
  obtain ⟨b, fs, r, m⟩ := st
  simp only at hm
  subst hm
  match fs, h, hs with
  | [], _, hs => simp [stepAfter] at hs
  | .array [] :: fs, h, _ => simp [Inv] at h
  | .array (v :: items) :: fs, h, hs =>
    simp only [Inv, List.length_cons] at h
    obtain ⟨hB, rfl, ho, hlt, hi⟩ := h
    simp only [stepAfter] at hs
    by_cases h1 : c = ','
    · subst h1
      rw [ite_eq_left rfl] at hs
      cases hs
      simp only [Inv, List.length_cons]
      exact ⟨hB, by simp [lead, itemLead], ho, hlt, hi⟩
    · rw [ite_eq_right h1] at hs
      by_cases h2 : c = ']'
      · subst h2
        rw [ite_eq_left rfl] at hs
        simp only [closeArray, Option.some.injEq] at hs
        subst hs
        refine inv_deliver (by omega) ?_ ho ?_ ?_
        · rw [write_closeArray]
          simp
        · exact itemsValid_of fun x hx => (hi x (List.mem_reverse.mp hx)).1
        · have := itemsDepth_le (k := B - fs.length - 1) (l := (v :: items).reverse) fun x hx => by
            have := (hi x (List.mem_reverse.mp hx)).2
            omega
          show itemsDepth _ + 1 + fs.length ≤ B
          omega
      · rw [ite_eq_right h2] at hs
        cases hs
  | .table [] key :: fs, h, _ => simp [Inv] at h
  | .table ((k, v) :: ms) key :: fs, h, hs =>
    simp only [Inv, List.length_cons] at h
    obtain ⟨hB, rfl, ho, hlt, hm, rfl⟩ := h
    simp only [stepAfter] at hs
    by_cases h1 : c = ','
    · subst h1
      rw [ite_eq_left rfl] at hs
      cases hs
      simp only [Inv, List.length_cons]
      exact ⟨hB, by simp [memberLead], ho, hlt, hm, rfl⟩
    · rw [ite_eq_right h1] at hs
      by_cases h2 : c = '}'
      · subst h2
        rw [ite_eq_left rfl] at hs
        simp only [closeTable, Option.some.injEq] at hs
        subst hs
        refine inv_deliver (by omega) ?_ ho ?_ ?_
        · rw [write_closeTable]
          simp
        · show (keysIncrease _ && membersValid _) = true
          simp only [Bool.and_eq_true]
          exact ⟨hm.2, membersValid_of fun x hx => (hm.1 x (List.mem_reverse.mp hx)).1⟩
        · have := membersDepth_le (k := B - fs.length - 1) (l := ((k, v) :: ms).reverse) fun x hx => by
            have := (hm.1 x (List.mem_reverse.mp hx)).2
            omega
          show membersDepth _ + 1 + fs.length ≤ B
          omega
      · rw [ite_eq_right h2] at hs
        cases hs

private theorem inv_value {B : Nat} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {c : Char}
    {st' : State} (h : Inv B cs ⟨b, fs, r, .value⟩) (hs : stepValue ⟨b, fs, r, .value⟩ c = some st') :
    Inv B (cs ++ [c]) st' := by
  simp only [Inv] at h
  obtain ⟨hB, rfl, ho⟩ := h
  unfold stepValue at hs
  by_cases hc : c = ']'
  · subst hc
    rw [ite_eq_left rfl] at hs
    match fs, hB, ho, hs with
    | .array [] :: fs, hB, ⟨ho, hlt, _⟩, hs =>
      simp only [closeArray, Option.some.injEq] at hs
      subst hs
      simp only [List.length_cons] at hB
      refine inv_deliver (by omega) ?_ ho rfl (by show 0 + 1 + fs.length ≤ B; omega)
      simp [lead, itemLead, write_array, writeItems]
    | [], _, _, hs => simp at hs
    | .array (_ :: _) :: _, _, _, hs => simp at hs
    | .table _ _ :: _, _, _, hs => simp at hs
  · rw [ite_eq_right hc] at hs
    rcases startValue_cases hs with ⟨w, hw, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hlt, rfl⟩ | ⟨rfl, hlt, rfl⟩ | ⟨n, hn, rfl⟩
    · simp only [Inv]
      refine ⟨hB, ?_, Nat.one_pos, ?_, ho⟩
      · cases w <;> (simp only [Scan.Word.chars, List.head?_cons, Option.some.injEq] at hw; subst hw; rfl)
      · cases w <;> decide
    · simp only [Inv]
      exact ⟨hB, by simp [escPart, escText_nil], trivial, trivial, ho⟩
    · have hlt : 0 < b := hlt
      simp only [Inv, List.length_cons]
      exact ⟨by omega, by simp [lead, itemLead], ho, by omega, fun _ h => absurd h List.not_mem_nil⟩
    · have hlt : 0 < b := hlt
      simp only [Inv, List.length_cons]
      exact ⟨by omega, by simp [memberLead], ho, by omega, ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩, rfl⟩
    · obtain ⟨hnk, htk⟩ := numStart_ok hn
      simp only [Inv]
      exact ⟨hB, by simp [htk], hnk, ho⟩

private theorem inv_key {B : Nat} {cs : List Char} {b : Nat} {ms : List (String × Value)} {key : Option String}
    {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Inv B cs ⟨b, .table ms key :: fs, r, .key⟩) (hs : stepKey ⟨b, .table ms key :: fs, r, .key⟩ c = some st') :
    Inv B (cs ++ [c]) st' := by
  simp only [Inv, List.length_cons] at h
  obtain ⟨hB, rfl, ho, hlt, hm, hk⟩ := h
  unfold stepKey at hs
  by_cases h1 : c = '"'
  · subst h1
    rw [ite_eq_left rfl] at hs
    cases hs
    simp only [Inv, List.length_cons]
    exact ⟨hB, by simp [escPart, escText_nil], rfl, trivial, ho, hlt, hm, hk⟩
  · rw [ite_eq_right h1] at hs
    by_cases h2 : c = '}'
    · subst h2
      rw [ite_eq_left rfl] at hs
      cases ms with
      | nil =>
        simp only [closeTable, Option.some.injEq] at hs
        subst hs
        refine inv_deliver (by omega) ?_ ho rfl (by show 0 + 1 + fs.length ≤ B; omega)
        simp [memberLead, write_table, writeMembers]
      | cons _ _ => simp at hs
    · rw [ite_eq_right h2] at hs
      cases hs

private theorem inv_colon {B : Nat} {cs : List Char} {b : Nat} {ms : List (String × Value)} {key : Option String}
    {fs : List Frame} {r : Option Value} {c : Char} {st' : State}
    (h : Inv B cs ⟨b, .table ms key :: fs, r, .colon⟩)
    (hs : stepColon ⟨b, .table ms key :: fs, r, .colon⟩ c = some st') : Inv B (cs ++ [c]) st' := by
  simp only [Inv, List.length_cons] at h
  obtain ⟨hB, k, rfl, rfl, ho, hlt, hm, ha⟩ := h
  unfold stepColon at hs
  by_cases h1 : c = ':'
  · subst h1
    rw [ite_eq_left rfl] at hs
    cases hs
    simp only [Inv, List.length_cons]
    exact ⟨hB, by simp [lead], ho, hlt, hm, k, rfl, ha⟩
  · rw [ite_eq_right h1] at hs
    cases hs

private theorem inv_literal {B : Nat} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value}
    {w : Scan.Word} {k : Nat} {c : Char} {st' : State} (h : Inv B cs ⟨b, fs, r, .literal w k⟩)
    (hs : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = some st') : Inv B (cs ++ [c]) st' := by
  simp only [Inv] at h
  obtain ⟨hB, rfl, hk0, hk, ho⟩ := h
  unfold stepLiteral at hs
  cases hr : w.chars[k]? with
  | none => rw [hr] at hs; cases hs
  | some x =>
    rw [hr] at hs
    simp only at hs
    by_cases hc : c = x
    · subst hc
      rw [ite_eq_left rfl] at hs
      have e : w.chars.take k ++ [c] = w.chars.take (k + 1) := by
        rw [List.take_add_one, hr]
        rfl
      by_cases hl : k + 1 = w.chars.length
      · rw [ite_eq_left hl] at hs
        cases hs
        refine inv_deliver hB ?_ ho (by cases w <;> rfl) ?_
        · rw [toList_word, List.append_assoc, e, List.take_of_length_le (by omega)]
        · have := outer_length ho
          cases w <;> simpa [Scan.Word.value, Value.depth] using this
      · rw [ite_eq_right hl] at hs
        cases hs
        simp only [Inv]
        exact ⟨hB, by rw [List.append_assoc, e], by omega, by omega, ho⟩
    · rw [ite_eq_right hc] at hs
      cases hs

private theorem inv_number {B : Nat} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {n : Num}
    {c : Char} {st' : State} (h : Inv B cs ⟨b, fs, r, .number n⟩)
    (hs : stepNumber ⟨b, fs, r, .number n⟩ n c = some st') : Inv B (cs ++ [c]) st' := by
  simp only [Inv] at h
  obtain ⟨hB, rfl, hn, ho⟩ := h
  unfold stepNumber at hs
  cases e : numStep n c with
  | next n' =>
    simp only [e] at hs
    cases hs
    simp only [Inv]
    exact ⟨hB, by simp [numStep_token e], numOk_step e hn, ho⟩
  | stop =>
    simp only [e] at hs
    cases hv : numFinal n with
    | none => rw [hv] at hs; cases hs
    | some v =>
      rw [hv, Option.bind_some] at hs
      obtain ⟨hw, hval, hd⟩ := num_value hn hv
      have hi : Inv B (lead fs ++ n.token.reverse) (deliver ⟨b, fs, r, .number n⟩ v) :=
        inv_deliver hB (by rw [hw]) ho hval (by rw [hd]; simpa using outer_length ho)
      exact inv_after hi (mode_deliver _ _) hs
  | dead => simp only [e] at hs; cases hs

private theorem inv_string {B : Nat} {cs : List Char} {b : Nat} {fs : List Frame} {r : Option Value} {key : Bool}
    {held : List Char} {e : Escape} {o : Order} {c : Char} {st' : State}
    (h : Inv B cs ⟨b, fs, r, .string key held e o⟩)
    (hs : stepString ⟨b, fs, r, .string key held e o⟩ key held e o c = some st') : Inv B (cs ++ [c]) st' := by
  cases key with
  | false =>
    simp only [Inv] at h
    obtain ⟨hB, rfl, rfl, he, ho⟩ := h
    by_cases hq : e = .none ∧ c = '"'
    · obtain ⟨rfl, rfl⟩ := hq
      simp only [stepString, ite_true, closeString, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
      subst hs
      refine inv_deliver hB ?_ ho rfl (by show 0 + fs.length ≤ B; simpa using outer_length ho)
      rw [write_string, String.toList_ofList]
      simp [escPart]
    · obtain ⟨held', e', o', rfl, ht, hK, he'⟩ := body_step hs (orun_free _) he hq
      rw [orun_free] at hK
      cases hK
      simp only [Inv]
      exact ⟨hB, by rw [ht]; simp, trivial, he', ho⟩
  | true =>
    match fs, h, hs with
    | [], h, _ => simp [Inv] at h
    | .array _ :: _, h, _ => simp [Inv] at h
    | .table ms k :: fs, h, hs =>
      simp only [Inv, List.length_cons] at h
      obtain ⟨hB, rfl, hK, he, ho, hlt, hm, hk⟩ := h
      by_cases hq : e = .none ∧ c = '"'
      · obtain ⟨rfl, rfl⟩ := hq
        simp only [stepString, ite_true, closeString] at hs
        cases o with
        | pre p => simp [Order.closes] at hs
        | free =>
          simp only [Order.closes, ite_true, closeKey, Option.some.injEq] at hs
          subst hs
          simp only [Inv, List.length_cons]
          refine ⟨hB, _, rfl, ?_, ho, hlt, hm, above_of_orun hk hK⟩
          rw [write_string, String.toList_ofList]
          simp [escPart]
      · obtain ⟨held', e', o', rfl, ht, hK', he'⟩ := body_step hs hK he hq
        simp only [Inv, List.length_cons]
        exact ⟨hB, by rw [ht]; simp, hK', he', ho, hlt, hm, hk⟩

private theorem inv_step {B : Nat} {cs : List Char} {st st' : State} {c : Char} (h : Inv B cs st)
    (hs : step st c = some st') : Inv B (cs ++ [c]) st' := by
  obtain ⟨b, fs, r, m⟩ := st
  cases m with
  | value => exact inv_value h hs
  | after => exact inv_after h rfl hs
  | literal w k => exact inv_literal h hs
  | number n => exact inv_number h hs
  | string key held e o => exact inv_string h hs
  | key =>
    match fs, h, hs with
    | .table ms k :: fs, h, hs => exact inv_key h hs
    | [], h, _ => simp [Inv] at h
    | .array _ :: _, h, _ => simp [Inv] at h
  | colon =>
    match fs, h, hs with
    | .table ms k :: fs, h, hs => exact inv_colon h hs
    | [], h, _ => simp [Inv] at h
    | .array _ :: _, h, _ => simp [Inv] at h

private theorem inv_run {B : Nat} : ∀ (cs : List Char) {pre : List Char} {st st' : State}, Inv B pre st →
    run st cs = some st' → Inv B (pre ++ cs) st'
  | [], pre, st, st', h, hr => by
    cases hr
    simpa using h
  | c :: cs, pre, st, st', h, hr => by
    rw [run_cons] at hr
    cases hs : step st c with
    | none => rw [hs] at hr; cases hr
    | some st₁ =>
      rw [hs, Option.bind_some] at hr
      simpa using inv_run cs (inv_step h hs) hr

private theorem inv_start (d : Nat) : Inv d [] (start d) := by
  simp only [Inv, start]
  exact ⟨rfl, rfl, trivial⟩

private theorem inv_done {B : Nat} {cs : List Char} {st : State} {v : Value} (h : Inv B cs st)
    (hd : done st = some v) : cs = (write v).toList ∧ v.Valid ∧ v.depth ≤ B := by
  obtain ⟨b, fs, r, m⟩ := st
  cases m <;> cases fs <;> simp [done] at hd
  simp only [Inv] at h
  obtain ⟨-, v', hr, rfl, hv, hd'⟩ := h
  rw [hr] at hd
  cases hd
  exact ⟨rfl, hv, hd'⟩

private theorem inv_finish {B : Nat} {cs : List Char} {st : State} {v : Value} (h : Inv B cs st)
    (hf : finish st = some v) : cs = (write v).toList ∧ v.Valid ∧ v.depth ≤ B := by
  obtain ⟨b, fs, r, m⟩ := st
  cases m with
  | number n =>
    simp only [finish, flush] at hf
    cases hv : numFinal n with
    | none => simp [hv] at hf
    | some v₀ =>
      simp only [Inv] at h
      obtain ⟨hB, rfl, hn, ho⟩ := h
      obtain ⟨hw, hval, hd⟩ := num_value hn hv
      have hi : Inv B (lead fs ++ n.token.reverse) (deliver ⟨b, fs, r, .number n⟩ v₀) :=
        inv_deliver hB (by rw [hw]) ho hval (by rw [hd]; simpa using outer_length ho)
      simp only [hv, Option.map_some, Option.bind_some] at hf
      exact inv_done hi hf
  | _ =>
    simp only [finish, flush, Option.bind_some] at hf
    exact inv_done h hf

private theorem sound {d : Nat} {cs : List Char} {v : Value} (h : (run (start d) cs).bind finish = some v) :
    v.Valid ∧ cs = (write v).toList ∧ v.depth ≤ d := by
  cases hr : run (start d) cs with
  | none => rw [hr] at h; cases h
  | some st =>
    rw [hr, Option.bind_some] at h
    obtain ⟨h1, h2, h3⟩ := inv_finish (inv_run cs (inv_start d) hr) h
    exact ⟨h2, by simpa using h1, h3⟩

theorem finish_run (d : Nat) (cs : List Char) (v : Value) :
    ((run (start d) cs).bind finish) = some v ↔ v.Valid ∧ cs = (write v).toList ∧ v.depth ≤ d := by
  constructor
  · exact sound
  · rintro ⟨hv, rfl, hd⟩
    obtain ⟨st, h₁, h₂⟩ := finish_write hv hd
    rw [h₁, Option.bind_some, h₂]

private theorem next_floor {o : Order} {c : Char} (h : floor o ≤ c.toNat) : ∃ o', o.next c = some o' := by
  cases o with
  | free => exact ⟨_, rfl⟩
  | pre rest =>
    cases rest with
    | nil => exact ⟨_, rfl⟩
    | cons d r =>
      simp only [floor] at h
      simp only [Order.next]
      by_cases hlt : d < c
      · exact ⟨_, ite_eq_left hlt⟩
      · have hn : ¬ d.toNat < c.toNat := hlt
        have he : c = d := Char.toNat_inj.mp (by omega)
        exact ⟨_, by rw [ite_eq_right hlt, ite_eq_left he]⟩

private theorem hexDigits_four (x : Nat) (hx : x < 65536) :
    hexDigits 4 x = [hexChar (x / 4096), hexChar (x / 256 % 16), hexChar (x / 16 % 16), hexChar (x % 16)] := by
  simp only [hexDigits, Nat.div_div_eq_div_mul, List.nil_append, List.cons_append]
  rw [show 16 * 16 = 256 by rfl, show 256 * 16 = 4096 by rfl, Nat.mod_eq_of_lt (show x / 4096 < 16 by omega)]

private theorem run_hex (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : List Char)
    {o o' : Order} {x : Nat} (hu : uCode x = true) (hf : floor o ≤ x) (hn : o.next (Char.ofNat x) = some o') :
    ∀ n, n ≤ 3 → run ⟨b, fs, r, .string key held (.unicode n (x / 16 ^ (4 - n))) o⟩ ((hexDigits 4 x).drop n) =
      some ⟨b, fs, r, .string key (Char.ofNat x :: held) .none o'⟩ := by
  have hlt := uCode_lt hu
  have d1 : x / 4096 < 16 := by omega
  have d2 : x / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
  have d3 : x / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
  have d4 : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have e2 : x / 4096 * 16 + x / 256 % 16 = x / 256 := by omega
  have e3 : x / 256 * 16 + x / 16 % 16 = x / 16 := by omega
  have e4 : x / 16 * 16 + x % 16 = x := by omega
  have z0 : x / 65536 = 0 := by omega
  have u1 : uAny (max (x / 4096 * 16 ^ (3 - 0)) (floor o)) ((x / 4096 + 1) * 16 ^ (3 - 0) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  have u2 : uAny (max (x / 256 * 16 ^ (3 - 1)) (floor o)) ((x / 256 + 1) * 16 ^ (3 - 1) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  have u3 : uAny (max (x / 16 * 16 ^ (3 - 2)) (floor o)) ((x / 16 + 1) * 16 ^ (3 - 2) - 1) = true :=
    uAny_of (n := x) (by simp; omega) (by simp; omega) hu
  intro n hn3
  rw [hexDigits_four x (by omega)]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.drop_zero, List.drop_succ_cons, run_cons, step, stepString, lowerHex_hexChar d1,
      lowerHex_hexChar d2, lowerHex_hexChar d3, lowerHex_hexChar d4, ite_false, ite_true,
      show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 3 by decide, Option.bind_some,
      e2, e3, e4, z0, u1, u2, u3, hu, addChar, hn, Option.map_some, run_nil, Nat.zero_mul, Nat.zero_add]

private theorem esc_complete (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : List Char)
    {e : Escape} {o : Order} (he : EscOk e o) :
    ∃ w held' o', run ⟨b, fs, r, .string key held e o⟩ w = some ⟨b, fs, r, .string key held' .none o'⟩ := by
  cases e with
  | none => exact ⟨[], held, o, rfl⟩
  | backslash =>
    have hv : (Char.ofNat 0x2029).toNat = 0x2029 := toNat_ofNat_valid (uCode_valid rfl)
    obtain ⟨o', ho'⟩ := next_floor (c := Char.ofNat 0x2029) (by rw [hv]; exact he)
    refine ⟨'u' :: hexDigits 4 0x2029, Char.ofNat 0x2029 :: held, o', ?_⟩
    rw [run_cons]
    simp only [step, stepString, ite_true, Option.bind_some]
    exact run_hex b fs r key held (x := 0x2029) rfl he ho' 0 (by decide)
  | unicode n code =>
    obtain ⟨hn, x, hu, hf, hx⟩ := he
    have hv : (Char.ofNat x).toNat = x := toNat_ofNat_valid (uCode_valid hu)
    obtain ⟨o', ho'⟩ := next_floor (c := Char.ofNat x) (by rw [hv]; exact hf)
    refine ⟨(hexDigits 4 x).drop n, Char.ofNat x :: held, o', ?_⟩
    rw [← hx]
    exact run_hex b fs r key held hu hf ho' n hn

private theorem order_complete (b : Nat) (fs : List Frame) (r : Option Value) (key : Bool) (held : List Char)
    (o : Order) :
    ∃ w held', run ⟨b, fs, r, .string key held .none o⟩ w = some ⟨b, fs, r, .string key held' .none .free⟩ := by
  cases o with
  | free => exact ⟨[], held, rfl⟩
  | pre p =>
    have ho : orun (.pre p) (p ++ [' ']) = some .free := by
      rw [orun_snoc, show orun (.pre p) p = some (.pre []) by simpa using orun_prefix p []]
      rfl
    exact ⟨_, _, run_escText b fs r key (p ++ [' ']) held ho⟩

private theorem run_literal (b : Nat) (fs : List Frame) (r : Option Value) (w : Scan.Word) {k : Nat}
    (hk0 : 0 < k) (hk : k < w.chars.length) :
    run ⟨b, fs, r, .literal w k⟩ (w.chars.drop k) = some (deliver ⟨b, fs, r, .value⟩ w.value) := by
  cases w <;> simp only [Scan.Word.chars, List.length_cons, List.length_nil] at hk
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
      simp [run_cons, step, stepLiteral, Scan.Word.chars, Scan.Word.value,
        deliver_mk b fs r (.literal .null 3) .value]
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
      simp [run_cons, step, stepLiteral, Scan.Word.chars, Scan.Word.value,
        deliver_mk b fs r (.literal .true 3) .value]
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;>
      simp [run_cons, step, stepLiteral, Scan.Word.chars, Scan.Word.value,
        deliver_mk b fs r (.literal .false 4) .value]

private theorem toString_lead (minus : Bool) {E : List Char} (hE : Lead E) :
    (toString (if minus then -(Rfc8259.digitsValue E : Int) else Rfc8259.digitsValue E)).toList =
      sign minus ++ E :=
  write_int minus hE

private theorem sci_exp {m : Nat} (minus : Bool) (h : (minus = false ∧ 16 ≤ m) ∨ (minus = true ∧ 5 ≤ m)) :
    16 ≤ (if minus then -(m : Int) else m) ∨ (if minus then -(m : Int) else m) ≤ -5 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · left
    simp only [Bool.false_eq_true, ite_false]
    omega
  · right
    simp only [ite_true]
    omega

private theorem lead_one {c : Char} (hc : c.isDigit = true) (h0 : c ≠ '0') : Lead [c] :=
  ⟨by simp, by simp [hc], by simpa using h0⟩

private theorem digits_snoc {F : List Char} (hF : ∀ c ∈ F, c.isDigit = true) {c : Char} (hc : c.isDigit = true) :
    ∀ x ∈ F ++ [c], x.isDigit = true := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact hF x hx
  · simp only [List.mem_singleton] at hx
    rw [hx]
    exact hc

private theorem num_complete {n : Num} (hn : NumOk n) :
    ∃ w v, (nrun n w).isSome ∧ (write v).toList = n.token.reverse ++ w ∧
      ((∃ z, v = .integer z) ∨ (∃ d, v = .decimal d)) := by
  obtain ⟨neg, hn⟩ := hn
  have g0 : ('0' : Char).isDigit = true := rfl
  have g1 : ('1' : Char).isDigit = true := rfl
  have g5 : ('5' : Char).isDigit = true := rfl
  have g6 : ('6' : Char).isDigit = true := rfl
  have g9 : ('9' : Char).isDigit = true := rfl
  have h1 : Lead ['1'] := lead_one g1 (by decide)
  cases hp : n.phase <;> simp only [hp] at hn
  case minus =>
    obtain ⟨rfl, ht⟩ := hn
    exact ⟨['1'], _, by simp [nrun, numStep, hp, numberChar, g1], (write_int true h1).trans (by rw [ht]; rfl),
      .inl ⟨_, rfl⟩⟩
  case zero =>
    exact ⟨['.', '0'], _, by simp [nrun, numStep, hp, numberChar, g0], (write_zero neg).trans (by rw [hn]; simp),
      .inr ⟨_, rfl⟩⟩
  case whole =>
    obtain ⟨P, hP, ht, -⟩ := hn
    exact ⟨[], _, rfl, (write_int neg hP).trans (by rw [ht, List.append_nil]), .inl ⟨_, rfl⟩⟩
  case pointZero =>
    exact ⟨['0'], _, by simp [nrun, numStep, hp, numberChar, g0], (write_zero neg).trans (by rw [hn]; simp),
      .inr ⟨_, rfl⟩⟩
  case point =>
    obtain ⟨P, hP, hl, ht, -⟩ := hn
    obtain ⟨v, hv, d, rfl⟩ := text_point neg hP hl
    exact ⟨['0'], .decimal d, by simp [nrun, numStep, hp, numberChar, g0], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
  case zeros =>
    obtain ⟨-, h3, ht⟩ := hn
    obtain ⟨v, hv, d, rfl⟩ := text_small neg h3 h1 (by decide)
    exact ⟨['1'], .decimal d, by simp [nrun, numStep, hp, numberChar, g1], by rw [hv, ht], .inr ⟨_, rfl⟩⟩
  case small =>
    obtain ⟨k, D, hk, hD, ht, -⟩ := hn
    by_cases h0 : D.getLast? = some '0'
    · obtain ⟨v, hv, d, rfl⟩ := text_small neg hk (lead_append hD (F := ['1']) (by decide)) (by simp)
      exact ⟨['1'], .decimal d, by simp [nrun, numStep, hp, numberChar, g1], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
    · obtain ⟨v, hv, d, rfl⟩ := text_small neg hk hD h0
      exact ⟨[], .decimal d, rfl, by rw [hv, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
  case fraction =>
    obtain ⟨P, F, hP, hl, hF, hFd, ht, -⟩ := hn
    by_cases h0 : F.getLast? = some '0'
    · obtain ⟨v, hv, d, rfl⟩ := text_frac neg hP hl (F := F ++ ['1']) (by simp) (digits_snoc hFd g1) (by simp)
      exact ⟨['1'], .decimal d, by simp [nrun, numStep, hp, numberChar, g1], by rw [hv, ht]; simp, .inr ⟨_, rfl⟩⟩
    · obtain ⟨v, hv, d, rfl⟩ := text_frac neg hP hl hF hFd h0
      exact ⟨[], .decimal d, rfl, by rw [hv, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
  case exponent =>
    obtain ⟨c, M, hc, hc0, hM, ht⟩ := hn
    have hE : Lead ['1', '6'] := ⟨by simp, by decide, by decide⟩
    have h16 : 16 ≤ Rfc8259.digitsValue ['1', '6'] := by
      have e := digitsValue_snoc ['1'] '6'
      have := digitsValue_pos h1
      have c6 : ('6' : Char).toNat = 54 := rfl
      simp only [List.cons_append, List.nil_append] at e
      omega
    obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp false (.inl ⟨rfl, h16⟩))
    refine ⟨['1', '6'], .decimal d, by simp [nrun, numStep, hp, numberChar, g1, g6], ?_, .inr ⟨_, rfl⟩⟩
    rw [hv, toString_lead false hE, ht]
    simp [sign]
  case expMinus =>
    obtain ⟨c, M, hc, hc0, hM, ht⟩ := hn
    have hE : Lead ['5'] := lead_one g5 (by decide)
    have h5 : 5 ≤ Rfc8259.digitsValue ['5'] := by
      have e := digitsValue_snoc [] '5'
      have c5 : ('5' : Char).toNat = 53 := rfl
      simp only [List.nil_append] at e
      omega
    obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp true (.inr ⟨rfl, h5⟩))
    refine ⟨['5'], .decimal d, by simp [nrun, numStep, hp, numberChar, g5], ?_, .inr ⟨_, rfl⟩⟩
    rw [hv, toString_lead true hE, ht]
    simp [sign]
  case power =>
    obtain ⟨c, M, E, minus, hc, hc0, hM, hE, ht⟩ := hn
    have hpos := digitsValue_pos hE
    by_cases hbig : (minus = false ∧ 16 ≤ Rfc8259.digitsValue E) ∨ (minus = true ∧ 5 ≤ Rfc8259.digitsValue E)
    · obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp minus hbig)
      exact ⟨[], .decimal d, rfl, by rw [hv, toString_lead minus hE, ht, List.append_nil], .inr ⟨_, rfl⟩⟩
    · have hE9 : Lead (E ++ ['9']) := lead_append hE (by decide)
      have h9 := digitsValue_snoc E '9'
      have c9 : ('9' : Char).toNat = 57 := rfl
      have hb : (minus = false ∧ 16 ≤ Rfc8259.digitsValue (E ++ ['9'])) ∨
          (minus = true ∧ 5 ≤ Rfc8259.digitsValue (E ++ ['9'])) := by
        cases minus
        · exact .inl ⟨rfl, by omega⟩
        · exact .inr ⟨rfl, by omega⟩
      obtain ⟨v, hv, d, rfl⟩ := text_sci neg hc hc0 hM (sci_exp minus hb)
      refine ⟨['9'], .decimal d, by simp [nrun, numStep, hp, numberChar, g9], ?_, .inr ⟨_, rfl⟩⟩
      rw [hv, toString_lead minus hE9, ht]
      simp

private def Settled (st : State) : Prop := st.mode = .after ∨ ∃ n v, st.mode = .number n ∧ numFinal n = some v

private theorem run_then_null {st st₁ : State} {w : List Char} (h : run st w = some st₁) (hm : st₁.mode = .value) :
    run st (w ++ Scan.Word.null.chars) = some (deliver st₁ .null) := by
  rw [run_append, h, Option.bind_some]
  exact run_word st₁ hm .null

private theorem settle {B : Nat} {cs : List Char} {st : State} (h : Inv B cs st) :
    ∃ w st', run st w = some st' ∧ Settled st' := by
  obtain ⟨b, fs, r, m⟩ := st
  cases m with
  | value => exact ⟨_, _, run_word ⟨b, fs, r, .value⟩ rfl .null, .inl (mode_deliver _ _)⟩
  | after => exact ⟨[], _, rfl, .inl rfl⟩
  | literal w k =>
    simp only [Inv] at h
    obtain ⟨-, -, hk0, hk, -⟩ := h
    exact ⟨_, _, run_literal b fs r w hk0 hk, .inl (mode_deliver _ _)⟩
  | number n =>
    simp only [Inv] at h
    obtain ⟨-, -, hn, -⟩ := h
    obtain ⟨w, v, hw, hv, hnum⟩ := num_complete hn
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hw
    refine ⟨w, _, run_number_of_nrun b fs r n w hn', .inr ⟨n', v, rfl, numFinal_of_write ?_ hnum⟩⟩
    rw [nrun_token n w hn', List.reverse_append, List.reverse_reverse, hv]
  | colon =>
    match fs, h with
    | .table ms k :: fs, _ =>
      have h₁ : run ⟨b, .table ms k :: fs, r, .colon⟩ [':'] = some ⟨b, .table ms k :: fs, r, .value⟩ := by
        simp [run_cons, step, stepColon]
      exact ⟨_, _, run_then_null h₁ rfl, .inl (mode_deliver _ _)⟩
    | [], h => simp [Inv] at h
    | .array _ :: _, h => simp [Inv] at h
  | key =>
    match fs, h with
    | .table [] k :: fs, _ =>
      have h₁ : run ⟨b, .table [] k :: fs, r, .key⟩ ['}'] =
          some (deliver ⟨b + 1, fs, r, .key⟩ (.table ([] : List (String × Value)).reverse.toArray)) := by
        simp [run_cons, step, stepKey, closeTable]
      exact ⟨_, _, h₁, .inl (mode_deliver _ _)⟩
    | .table ((k₀, v₀) :: ms) k :: fs, h =>
      simp only [Inv] at h
      obtain ⟨-, -, -, -, -, hk⟩ := h
      simp only [List.head?_cons, Option.map_some] at hk
      subst hk
      have ho : orun (keyOrder (.table ((k₀, v₀) :: ms) (some k₀) :: fs))
          (String.ofList (k₀.toList ++ [' '])).toList = some .free := by
        rw [String.toList_ofList]
        simp only [keyOrder]
        rw [orun_snoc, show orun (.pre k₀.toList) k₀.toList = some (.pre []) by simpa using orun_prefix k₀.toList []]
        rfl
      have h₁ : run ⟨b, .table ((k₀, v₀) :: ms) (some k₀) :: fs, r, .key⟩
          ((write (.string (String.ofList (k₀.toList ++ [' '])))).toList ++ [':']) =
          some ⟨b, .table ((k₀, v₀) :: ms) (some (String.ofList (k₀.toList ++ [' ']))) :: fs, r, .value⟩ := by
        rw [run_append, key_run b fs r _ _ _ ho, Option.bind_some]
        simp [run_cons, step, stepColon]
      exact ⟨_, _, run_then_null h₁ rfl, .inl (mode_deliver _ _)⟩
    | [], h => simp [Inv] at h
    | .array _ :: _, h => simp [Inv] at h
  | string key held e o =>
    cases key with
    | false =>
      simp only [Inv] at h
      obtain ⟨-, -, -, he, -⟩ := h
      obtain ⟨w, held', o', hw⟩ := esc_complete b fs r false held he
      have h₁ : run ⟨b, fs, r, .string false held e o⟩ (w ++ ['"']) =
          some (deliver ⟨b, fs, r, .string false held' .none o'⟩ (.string (String.ofList held'.reverse))) := by
        rw [run_append, hw, Option.bind_some]
        simp [run_cons, step, stepString, closeString]
      exact ⟨_, _, h₁, .inl (mode_deliver _ _)⟩
    | true =>
      match fs, h with
      | .table ms k :: fs, h =>
        simp only [Inv] at h
        obtain ⟨-, -, -, he, -⟩ := h
        obtain ⟨w, held', o', hw⟩ := esc_complete b (.table ms k :: fs) r true held he
        obtain ⟨w₂, held'', hw₂⟩ := order_complete b (.table ms k :: fs) r true held' o'
        have h₁ : run ⟨b, .table ms k :: fs, r, .string true held e o⟩ (w ++ w₂ ++ ['"', ':']) =
            some ⟨b, .table ms (some (String.ofList held''.reverse)) :: fs, r, .value⟩ := by
          rw [run_append, run_append, hw, Option.bind_some, hw₂, Option.bind_some]
          simp [run_cons, step, stepString, closeString, Order.closes, closeKey, stepColon]
        exact ⟨_, _, run_then_null h₁ rfl, .inl (mode_deliver _ _)⟩
      | [], h => simp [Inv] at h
      | .array _ :: _, h => simp [Inv] at h

private theorem length_deliver (st : State) (v : Value) : (deliver st v).frames.length = st.frames.length := by
  obtain ⟨b, fs, r, m⟩ := st
  cases fs with
  | nil => rfl
  | cons f fs => cases f <;> rfl

private theorem close_after {B : Nat} : ∀ (k : Nat) {cs : List Char} {st : State}, st.frames.length = k →
    Inv B cs st → st.mode = .after → ∃ w v, (∀ c ∈ w, numberChar c = false) ∧ (run st w).bind finish = some v
  | 0, cs, ⟨b, fs, r, m⟩, hk, h, hm => by
    simp only at hk hm
    subst hm
    cases fs with
    | cons _ _ => simp at hk
    | nil =>
      simp only [Inv] at h
      obtain ⟨-, v, hr, -⟩ := h
      exact ⟨[], v, by simp, by simp [finish, flush, done, hr]⟩
  | k + 1, cs, ⟨b, fs, r, m⟩, hk, h, hm => by
    simp only at hk hm
    subst hm
    cases fs with
    | nil => simp at hk
    | cons f fs =>
      have hfs : fs.length = k := by simpa using hk
      have hc : ∃ c, numberChar c = false ∧ ∃ st', stepAfter ⟨b, f :: fs, r, .after⟩ c = some st' ∧
          st'.frames.length = k ∧ st'.mode = .after := by
        cases f with
        | array items =>
          exact ⟨']', rfl, deliver ⟨b + 1, fs, r, .after⟩ (.array items.reverse.toArray),
            by simp [stepAfter, closeArray], by rw [length_deliver]; exact hfs, mode_deliver _ _⟩
        | table ms key =>
          exact ⟨'}', rfl, deliver ⟨b + 1, fs, r, .after⟩ (.table ms.reverse.toArray),
            by simp [stepAfter, closeTable], by rw [length_deliver]; exact hfs, mode_deliver _ _⟩
      obtain ⟨c, hc, st', hs, hk', hm'⟩ := hc
      have h' := inv_after h rfl hs
      obtain ⟨w, v, hw, hv⟩ := close_after k hk' h' hm'
      refine ⟨c :: w, v, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hw x hx
      · rw [run_cons]
        simp only [step, hs, Option.bind_some]
        exact hv

private theorem settle_number {B : Nat} {cs : List Char} {st : State} {n : Num} {v₀ : Value} (h : Inv B cs st)
    (hm : st.mode = .number n) (hv : numFinal n = some v₀) : ∃ w v, (run st w).bind finish = some v := by
  obtain ⟨b, fs, r, m⟩ := st
  simp only at hm
  subst hm
  simp only [Inv] at h
  obtain ⟨hB, rfl, hn, ho⟩ := h
  obtain ⟨hw, hval, hd⟩ := num_value hn hv
  have hi : Inv B (lead fs ++ n.token.reverse) (deliver ⟨b, fs, r, .number n⟩ v₀) :=
    inv_deliver hB (by rw [hw]) ho hval (by rw [hd]; simpa using outer_length ho)
  obtain ⟨w, v, hc, h'⟩ := close_after _ rfl hi (mode_deliver _ _)
  refine ⟨w, v, ?_⟩
  cases w with
  | nil => simpa [finish, flush, hv] using h'
  | cons c w =>
    have hcn := hc c List.mem_cons_self
    rw [run_cons] at h' ⊢
    have e : step ⟨b, fs, r, .number n⟩ c = step (deliver ⟨b, fs, r, .number n⟩ v₀) c := by
      simp [step, stepNumber, numStep, hcn, hv]
    rw [e]
    exact h'

private theorem completion {B : Nat} {cs : List Char} {st : State} (h : Inv B cs st) :
    ∃ w v, (run st w).bind finish = some v := by
  obtain ⟨w₁, st₁, h₁, hs⟩ := settle h
  have hi := inv_run w₁ h h₁
  rcases hs with hm | ⟨n, v₀, hm, hv⟩
  · obtain ⟨w₂, v, -, h₂⟩ := close_after _ rfl hi hm
    exact ⟨w₁ ++ w₂, v, by rw [run_append, h₁, Option.bind_some]; exact h₂⟩
  · obtain ⟨w₂, v, h₂⟩ := settle_number hi hm hv
    exact ⟨w₁ ++ w₂, v, by rw [run_append, h₁, Option.bind_some]; exact h₂⟩

theorem alive_run (d : Nat) (cs : List Char) :
    (run (start d) cs).isSome ↔ ∃ rest v, v.Valid ∧ cs ++ rest = (write v).toList ∧ v.depth ≤ d := by
  constructor
  · intro h
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rest, v, hv⟩ := completion (inv_run cs (inv_start d) hst)
    refine ⟨rest, v, ?_⟩
    have : (run (start d) (cs ++ rest)).bind finish = some v := by
      rw [run_append, hst, Option.bind_some]
      exact hv
    exact (finish_run d _ v).mp this
  · rintro ⟨rest, v, hv, he, hd⟩
    obtain ⟨st, h₁, -⟩ := finish_write hv hd
    rw [← he, run_append] at h₁
    cases h : run (start d) cs with
    | none => rw [h] at h₁; cases h₁
    | some _ => rfl

private theorem ne_wide {c d : Char} (hc : 0x80 ≤ c.toNat) (hd : d.toNat < 0x80) : c ≠ d := by
  rintro rfl
  omega

private theorem isDigit_wide {c : Char} (hc : 0x80 ≤ c.toNat) : c.isDigit = false := by
  cases h : c.isDigit with
  | false => rfl
  | true =>
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    have : c.toNat ≤ 57 := h.2
    omega

private theorem numberChar_wide {c : Char} (hc : 0x80 ≤ c.toNat) : numberChar c = false := by
  simp [numberChar, isDigit_wide hc, ne_wide hc (d := '.') (by decide), ne_wide hc (d := 'e') (by decide),
    ne_wide hc (d := 'E') (by decide), ne_wide hc (d := '+') (by decide), ne_wide hc (d := '-') (by decide)]

private theorem stepAfter_wide (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) : stepAfter st c = none := by
  have h1 := ne_wide (d := ',') hc (by decide)
  have h2 := ne_wide (d := ']') hc (by decide)
  have h3 := ne_wide (d := '}') hc (by decide)
  unfold stepAfter
  split <;> simp [h1, h2, h3]

private theorem lowerHex_wide {c : Char} (hc : 0x80 ≤ c.toNat) : lowerHex? c = none := by
  unfold lowerHex?
  have h1 : ¬(c ≤ '9') := fun h => by
    have : c.toNat ≤ 57 := h
    omega
  have h2 : ¬(c ≤ 'f') := fun h => by
    have : c.toNat ≤ 102 := h
    omega
  simp [h1, h2]

private theorem short_wide {c : Char} (hc : 0x80 ≤ c.toNat) : short? c = none := by
  simp [short?, ne_wide hc (d := '"') (by decide), ne_wide hc (d := '\\') (by decide),
    ne_wide hc (d := 'b') (by decide), ne_wide hc (d := 't') (by decide), ne_wide hc (d := 'n') (by decide),
    ne_wide hc (d := 'f') (by decide), ne_wide hc (d := 'r') (by decide)]

private theorem word_narrow {w : Scan.Word} {k : Nat} {r : Char} (h : w.chars[k]? = some r) : r.toNat < 0x80 := by
  have hm := List.mem_of_getElem? h
  cases w <;> simp [Scan.Word.chars] at hm <;> rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem next_isSome {o : Order} {c : Char} : (o.next c).isSome = true ↔ floor o ≤ c.toNat := by
  constructor
  · intro h
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp h
    exact floor_le ho'
  · intro h
    obtain ⟨o', ho'⟩ := next_floor h
    rw [ho']
    rfl

private theorem step_wide_iff (st : State) {c : Char} (hc : 0x80 ≤ c.toNat) :
    (step st c).isSome = true ↔
      ∃ key held o, st.mode = .string key held .none o ∧ raw c = true ∧ floor o ≤ c.toNat := by
  have ne : ∀ d : Char, d.toNat < 0x80 → c ≠ d := fun d hd => ne_wide hc hd
  obtain ⟨b, fs, r, m⟩ := st
  cases m with
  | value =>
    have : stepValue ⟨b, fs, r, .value⟩ c = none := by
      simp [stepValue, startValue, ne ']' (by decide), ne 'n' (by decide), ne 't' (by decide), ne 'f' (by decide),
        ne '"' (by decide), ne '[' (by decide), ne '{' (by decide), ne '-' (by decide), ne '0' (by decide),
        isDigit_wide hc]
    simp [step, this]
  | key =>
    have : stepKey ⟨b, fs, r, .key⟩ c = none := by
      simp [stepKey, ne '"' (by decide), ne '}' (by decide)]
    simp [step, this]
  | colon =>
    have : stepColon ⟨b, fs, r, .colon⟩ c = none := by
      simp [stepColon, ne ':' (by decide)]
    simp [step, this]
  | after => simp [step, stepAfter_wide _ hc]
  | literal w k =>
    have : stepLiteral ⟨b, fs, r, .literal w k⟩ w k c = none := by
      unfold stepLiteral
      split
      · rename_i x hx
        rw [ite_eq_right (ne x (word_narrow hx))]
      · rfl
    simp [step, this]
  | number n =>
    have : stepNumber ⟨b, fs, r, .number n⟩ n c = none := by
      simp only [stepNumber, numStep, numberChar_wide hc, Bool.not_false, ite_true]
      cases numFinal n with
      | none => rfl
      | some v => simp [stepAfter_wide _ hc]
    simp [step, this]
  | string key held e o =>
    cases e with
    | none =>
      simp only [step, stepString, ne '"' (by decide), ne '\\' (by decide), ite_false]
      cases hr : raw c with
      | false => simp
      | true =>
        simp only [ite_true, addChar, Option.isSome_map, next_isSome]
        constructor
        · intro h
          exact ⟨key, held, o, rfl, by simp, h⟩
        · rintro ⟨_, _, _, hm, _, h⟩
          cases hm
          exact h
    | backslash =>
      have : stepString ⟨b, fs, r, .string key held .backslash o⟩ key held .backslash o c = none := by
        simp [stepString, ne 'u' (by decide), short_wide hc]
      simp [step, this]
    | unicode n code =>
      have : stepString ⟨b, fs, r, .string key held (.unicode n code) o⟩ key held (.unicode n code) o c = none := by
        simp [stepString, lowerHex_wide hc]
      simp [step, this]

private def RawRange (x : Nat) : Prop :=
  (0xA0 ≤ x ∧ x ≤ 0x2027) ∨ (0x202A ≤ x ∧ x ≤ 0xD7FF) ∨ (0xE000 ≤ x ∧ x ≤ 0x10FFFF)

private theorem rawAny_spec {a hi : Nat} (h : rawAny a hi = true) : ∃ x, a ≤ x ∧ x ≤ hi ∧ RawRange x := by
  simp only [rawAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at h
  rcases h with h | h | h
  · by_cases ha : a ≤ 0xA0
    · exact ⟨0xA0, ha, h.2.1, .inl ⟨by decide, by decide⟩⟩
    · exact ⟨a, Nat.le_refl _, h.2.2, .inl ⟨by omega, h.1⟩⟩
  · by_cases ha : a ≤ 0x202A
    · exact ⟨0x202A, ha, h.2.1, .inr (.inl ⟨by decide, by decide⟩)⟩
    · exact ⟨a, Nat.le_refl _, h.2.2, .inr (.inl ⟨by omega, h.1⟩)⟩
  · by_cases ha : a ≤ 0xE000
    · exact ⟨0xE000, ha, h.2.1, .inr (.inr ⟨by decide, by decide⟩)⟩
    · exact ⟨a, Nat.le_refl _, h.2.2, .inr (.inr ⟨by omega, h.1⟩)⟩

private theorem rawAny_of {a hi x : Nat} (h1 : a ≤ x) (h2 : x ≤ hi) (h : RawRange x) : rawAny a hi = true := by
  simp only [rawAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold RawRange at h
  omega

private theorem mustEscape_iff {c : Char} :
    mustEscape c = true ↔ c.toNat < 0x20 ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∨ c.toNat = 0x2028 ∨
      c.toNat = 0x2029 := by
  simp [mustEscape, or_assoc]

private theorem raw_wide {c : Char} (hc : 0x80 ≤ c.toNat) : raw c = true ↔ RawRange c.toNat := by
  have h1 := ne_wide (d := '"') hc (by decide)
  have h2 := ne_wide (d := '\\') hc (by decide)
  have hv : c.toNat.isValidChar := c.valid
  have e : raw c = true ↔ ¬(c.toNat < 0x20 ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∨ c.toNat = 0x2028 ∨
      c.toNat = 0x2029) := by
    rw [← mustEscape_iff]
    simp [raw, h1, h2]
  rw [e]
  unfold RawRange
  rcases hv with hv | hv <;> omega

private theorem stepRange_spec {st : State} {lo hi : Nat} (h : stepRange st lo hi = true) :
    ∃ key held o, st.mode = .string key held .none o ∧ rawAny (max lo (floor o)) hi = true := by
  unfold stepRange at h
  split at h
  · rename_i key held o hm
    exact ⟨key, held, o, hm, h⟩
  · cases h

theorem stepRange_iff (st : State) {lo hi : Nat} (hlo : 0x80 ≤ lo) :
    stepRange st lo hi = true ↔ ∃ c : Char, lo ≤ c.toNat ∧ c.toNat ≤ hi ∧ (step st c).isSome = true := by
  constructor
  · intro h
    obtain ⟨key, held, o, hm, ha⟩ := stepRange_spec h
    obtain ⟨x, h1, h2, h3⟩ := rawAny_spec ha
    have hlx : lo ≤ x := Nat.le_trans (Nat.le_max_left _ _) h1
    have hfx : floor o ≤ x := Nat.le_trans (Nat.le_max_right _ _) h1
    have hx : x.isValidChar := by
      unfold RawRange at h3
      rcases h3 with h3 | h3 | h3
      · left; omega
      · left; omega
      · right; omega
    have hv := toNat_ofNat_valid hx
    refine ⟨Char.ofNat x, by rw [hv]; exact hlx, by rw [hv]; exact h2, ?_⟩
    rw [step_wide_iff _ (by rw [hv]; omega)]
    exact ⟨key, held, o, hm, (raw_wide (by rw [hv]; omega)).mpr (by rw [hv]; exact h3), by rw [hv]; exact hfx⟩
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨key, held, o, hm, hr, hf⟩ := (step_wide_iff st (by omega)).mp h3
    unfold stepRange
    rw [hm]
    exact rawAny_of (Nat.max_le.mpr ⟨h1, hf⟩) h2 ((raw_wide (by omega)).mp hr)

end CScan

end ExactJSON
