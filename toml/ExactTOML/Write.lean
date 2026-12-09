module

public import ExactTOML.ReadLaws
meta import ExactJSON.Kill

/-!
A writer of TOML, for the tables that TOML texts hold: a line `"key" = value` for each member, each value an inline
table `{"key" = value, ...}`, an array `[value, ...]`, a basic string, a boolean, an integer in decimal, or a decimal
`⟨negative, m, q⟩` as `[-]{m}e{q}`, so `-0e0` for negative zero. A basic string escapes `"` and `\` with a backslash,
and the control characters but tab, and U+007F, as `\u00XX`.

The text of a valid table with no null in it holds the table (`holds_write`). So the values that bytes read as, within
the bound, are exactly the valid tables with no null in them, no deeper than the bound (`read_values`).
-/

@[expose] public section

namespace ExactJSON.TOML

/-! ### The writer -/

/-- A character as a basic string writes it: `"` and `\` after a backslash, a control character but tab, and U+007F,
as `\u00XX`, and any other as itself. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if basicUnescaped c then [c]
  else ['\\', 'u', '0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)]

/-- The basic string of `s`, between quotation marks. -/
def basicText (s : String) : List Char := '"' :: (s.toList.flatMap escapeChar ++ ['"'])

/-- A minus sign when negative, else nothing. -/
def minusText (negative : Bool) : List Char := if negative then ['-'] else []

/-- An integer in decimal. -/
def integerText (n : Int) : List Char := minusText (decide (n < 0)) ++ Nat.toDigits 10 n.natAbs

/-- A decimal `⟨negative, m, q⟩`: a minus sign when negative, the digits of `m`, `e`, and the exponent `q`. -/
def decimalText (d : Decimal) : List Char :=
  minusText d.negative ++ (Nat.toDigits 10 d.digits ++
    'e' :: (minusText (decide (d.exponent < 0)) ++ Nat.toDigits 10 d.exponent.natAbs))

mutual

/-- The TOML text of a value. A null, which TOML has none of, as `null`, which no TOML text reads. -/
def valueText : Value → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .boolean true => ['t', 'r', 'u', 'e']
  | .boolean false => ['f', 'a', 'l', 's', 'e']
  | .integer n => integerText n
  | .decimal d => decimalText d
  | .string s => basicText s
  | .array ⟨items⟩ => '[' :: itemsText items
  | .table ⟨members⟩ => '{' :: membersText members

/-- The items of an array, with `, ` between them, and the `]` after them. -/
def itemsText : List Value → List Char
  | [] => [']']
  | [v] => valueText v ++ [']']
  | v :: rest => valueText v ++ (',' :: ' ' :: itemsText rest)

/-- The key/value pairs of an inline table, with `, ` between them, and the `}` after them. -/
def membersText : List (String × Value) → List Char
  | [] => ['}']
  | [(k, v)] => basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ ['}']))
  | (k, v) :: rest => basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ (',' :: ' ' :: membersText rest)))

end

/-- The lines of a table's members, each `"key" = value`. -/
def tableText : List (String × Value) → List Char
  | [] => []
  | (k, v) :: rest => basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ ('\n' :: tableText rest)))

/-- The TOML text of the table with members `ms`. -/
def write (ms : Array (String × Value)) : String := String.ofList (tableText ms.toList)

/-! ### Strings -/

theorem hexValue?_hexChar : ∀ n, n < 16 → Rfc8259.hexValue? (hexChar n) = some n := by decide

theorem basicString?_cons {c : Char} (h1 : c ≠ '"') (h2 : c ≠ '\\') (r : List Char) :
    basicString? (c :: r) = if basicUnescaped c then consText c (basicString? r) else none := by
  rw [basicString?.eq_def]
  split <;> simp_all

theorem codePoint?_control {c : Char} (h : c.toNat < 0x80) :
    codePoint? ['0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)] = some c := by
  have hhi := hexValue?_hexChar (c.toNat / 16) (by omega)
  have hlo := hexValue?_hexChar (c.toNat % 16) (by omega)
  have h0 : Rfc8259.hexValue? '0' = some 0 := by decide
  simp only [codePoint?, List.foldlM_cons, List.foldlM_nil, h0, hhi, hlo, Option.map_some, Option.bind_eq_bind,
    Option.bind_some]
  have hc : ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
  simp only [pure, hc, Option.bind_some]
  rw [ite_eq_left (Or.inl (by omega)), Char.ofNat_toNat]

theorem basicString?_escape (rest : List Char) :
    ∀ cs : List Char, basicString? (cs.flatMap escapeChar ++ '"' :: rest) = some (cs, rest)
  | [] => by simp [basicString?]
  | c :: cs => by
    have ih := basicString?_escape rest cs
    rw [List.flatMap_cons, List.append_assoc]
    unfold escapeChar
    by_cases hq : c = '"'
    · subst hq
      rw [ite_eq_left rfl]
      show basicString? ('\\' :: '"' :: (cs.flatMap escapeChar ++ '"' :: rest)) = _
      rw [show basicString? ('\\' :: '"' :: (cs.flatMap escapeChar ++ '"' :: rest)) =
        consText '"' (basicString? (cs.flatMap escapeChar ++ '"' :: rest)) from rfl, ih]
      rfl
    · rw [ite_eq_right hq]
      by_cases hb : c = '\\'
      · subst hb
        rw [ite_eq_left rfl]
        show basicString? ('\\' :: '\\' :: (cs.flatMap escapeChar ++ '"' :: rest)) = _
        rw [show basicString? ('\\' :: '\\' :: (cs.flatMap escapeChar ++ '"' :: rest)) =
          consText '\\' (basicString? (cs.flatMap escapeChar ++ '"' :: rest)) from rfl, ih]
        rfl
      · rw [ite_eq_right hb]
        by_cases hu : basicUnescaped c = true
        · rw [ite_eq_left hu]
          show basicString? (c :: (cs.flatMap escapeChar ++ '"' :: rest)) = _
          rw [basicString?_cons hq hb, ite_eq_left hu, ih]
          rfl
        · rw [ite_eq_right hu]
          have hlt : c.toNat < 0x80 := by
            rcases Nat.lt_or_ge c.toNat 0x80 with h | h
            · exact h
            · refine absurd ?_ hu
              simp only [basicUnescaped, Bool.or_eq_true, decide_eq_true_eq]
              exact Or.inr h
          show basicString? ('\\' :: 'u' :: '0' :: '0' :: hexChar (c.toNat / 16) :: hexChar (c.toNat % 16) ::
            (cs.flatMap escapeChar ++ '"' :: rest)) = _
          rw [show basicString? ('\\' :: 'u' :: '0' :: '0' :: hexChar (c.toNat / 16) :: hexChar (c.toNat % 16) ::
            (cs.flatMap escapeChar ++ '"' :: rest)) =
            (match codePoint? ['0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)] with
              | some x => consText x (basicString? (cs.flatMap escapeChar ++ '"' :: rest))
              | none => none) from rfl, codePoint?_control hlt, ih]
          rfl

theorem string?_basic {X : List Char} (h : ∀ r, X ≠ '"' :: '"' :: r) : string? ('"' :: X) = basicString? X := by
  rw [string?.eq_def]
  split <;> simp_all

theorem escapeChar_head (c : Char) : ∃ x t, escapeChar c = x :: t ∧ x ≠ '"' := by
  unfold escapeChar
  split
  · exact ⟨_, _, rfl, by decide⟩
  · split
    · exact ⟨_, _, rfl, by decide⟩
    · split
      · rename_i h1 _ _
        exact ⟨_, _, rfl, h1⟩
      · exact ⟨_, _, rfl, by decide⟩

/-- What may follow a value that the writer writes: a newline, a comma, or the end of an array or an inline table. -/
def Follows (s : List Char) : Prop := ∃ c t, s = c :: t ∧ (c = '\n' ∨ c = ',' ∨ c = ']' ∨ c = '}')

theorem Follows.ne_quote {s : List Char} (h : Follows s) : ∀ r, s ≠ '"' :: r := by
  obtain ⟨c, t, rfl, hc⟩ := h
  intro r he
  cases he
  rcases hc with h | h | h | h <;> exact absurd h (by decide)

theorem scalar?_string (s : String) {rest : List Char} (hr : Follows rest) :
    scalar? (basicText s ++ rest) = some (.string s, rest) := by
  have hs : string? (basicText s ++ rest) = some (s.toList, rest) := by
    show string? ('"' :: (s.toList.flatMap escapeChar ++ ['"'] ++ rest)) = _
    rw [List.append_assoc, List.singleton_append, string?_basic, basicString?_escape]
    intro r he
    cases hcs : s.toList with
    | nil =>
      rw [hcs] at he
      simp only [List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at he
      exact hr.ne_quote r he
    | cons c cs =>
      rw [hcs, List.flatMap_cons] at he
      obtain ⟨x, t, hx, hne⟩ := escapeChar_head c
      rw [hx] at he
      simp only [List.cons_append, List.cons.injEq] at he
      exact hne he.1
  unfold scalar?
  rw [hs]
  simp only [String.ofList_toList]

/-! ### Numbers -/

theorem moreDigits_cons {ok : Char → Bool} {c : Char} (hc : c ≠ '_') (r : List Char) :
    moreDigits ok (c :: r) = if ok c then (c :: (moreDigits ok r).1, (moreDigits ok r).2) else ([], c :: r) := by
  rw [moreDigits.eq_def]
  split <;> simp_all

/-- A character that ends the digits of a number that the writer writes. -/
def EndsDigits (c : Char) : Prop := c = '\n' ∨ c = ',' ∨ c = ']' ∨ c = '}' ∨ c = 'e'

theorem EndsDigits.not_digit {c : Char} (h : EndsDigits c) : c.isDigit = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem EndsDigits.ne_underscore {c : Char} (h : EndsDigits c) : c ≠ '_' := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem moreDigits_digits {c : Char} (hc : EndsDigits c) (t : List Char) :
    ∀ ds : List Char, (∀ x ∈ ds, x.isDigit = true) → moreDigits Char.isDigit (ds ++ c :: t) = (ds, c :: t)
  | [], _ => by
    rw [List.nil_append, moreDigits_cons hc.ne_underscore, hc.not_digit]
    rfl
  | x :: ds, h => by
    have hx := h x List.mem_cons_self
    have hx' : x ≠ '_' := by
      rintro rfl
      exact absurd hx (by decide)
    rw [List.cons_append, moreDigits_cons hx', hx,
      moreDigits_digits hc t ds fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem isDigit_toDigits (m : Nat) : ∀ x ∈ Nat.toDigits 10 m, x.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem digits?_toDigits {c : Char} (hc : EndsDigits c) (t : List Char) (m : Nat) :
    digits? Char.isDigit (Nat.toDigits 10 m ++ c :: t) = some (Nat.toDigits 10 m, c :: t) := by
  obtain ⟨x, ds, hx⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
  have hd := isDigit_toDigits m
  rw [hx] at hd ⊢
  rw [List.cons_append, digits?, ite_eq_left (hd x List.mem_cons_self),
    moreDigits_digits hc t ds fun y hy => hd y (List.mem_cons_of_mem _ hy)]

theorem unsignedDec?_cons {c : Char} (hc : c ≠ '0') (r : List Char) :
    unsignedDec? (c :: r) =
      if '1' ≤ c && c ≤ '9' then some (c :: (moreDigits Char.isDigit r).1, (moreDigits Char.isDigit r).2)
      else none := by
  rw [unsignedDec?.eq_def]
  split <;> simp_all

theorem unsignedDec?_toDigits {c : Char} (hc : EndsDigits c) (t : List Char) (m : Nat) :
    unsignedDec? (Nat.toDigits 10 m ++ c :: t) = some (Nat.toDigits 10 m, c :: t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.toDigits_zero]
    rfl
  · obtain ⟨x, ds, hx⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    have hd := isDigit_toDigits m
    have h0 := toDigits_head?_ne_zero m hm
    rw [hx] at hd h0 ⊢
    have hx0 : x ≠ '0' := fun e => h0 (by rw [e]; rfl)
    have hxd : x.isDigit = true := hd x List.mem_cons_self
    have h19 : ('1' ≤ x && x ≤ '9') = true := by
      have hn : x.toNat ≠ ('0' : Char).toNat := fun e => hx0 (Char.toNat_inj.mp e)
      have hr := Char.isDigit_iff_toNat.mp hxd
      have e0 : ('0' : Char).toNat = 48 := rfl
      have e1 : ('1' : Char).toNat = 49 := rfl
      have e9 : ('9' : Char).toNat = 57 := rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val]
      constructor <;> omega
    rw [List.cons_append, unsignedDec?_cons hx0, ite_eq_left h19,
      moreDigits_digits hc t ds fun y hy => hd y (List.mem_cons_of_mem _ hy)]

theorem sign_digits (t : List Char) (m : Nat) : sign (Nat.toDigits 10 m ++ t) = (false, Nat.toDigits 10 m ++ t) := by
  obtain ⟨x, ds, hx⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
  have hxd := isDigit_toDigits m x (by rw [hx]; exact List.mem_cons_self)
  rw [hx, List.cons_append, sign.eq_def]
  split
  · rename_i r heq
    simp only [List.cons.injEq] at heq
    rw [heq.1] at hxd
    exact absurd hxd (by decide)
  · rename_i r heq
    simp only [List.cons.injEq] at heq
    rw [heq.1] at hxd
    exact absurd hxd (by decide)
  · rfl

theorem sign_minus (b : Bool) (m : Nat) (X : List Char) :
    sign (minusText b ++ (Nat.toDigits 10 m ++ X)) = (b, Nat.toDigits 10 m ++ X) := by
  cases b
  · exact sign_digits X m
  · rfl

theorem decimal?_integer (n : Int) {c : Char} (hc : c = '\n' ∨ c = ',' ∨ c = ']' ∨ c = '}') (t : List Char) :
    decimal? (integerText n ++ c :: t) = some (.integer n, c :: t) := by
  have he : EndsDigits c := by rcases hc with h | h | h | h <;> simp [EndsDigits, h]
  have hsign : sign (integerText n ++ c :: t) = (decide (n < 0), Nat.toDigits 10 n.natAbs ++ c :: t) := by
    unfold integerText
    rw [List.append_assoc]
    exact sign_minus _ _ _
  unfold decimal?
  rw [hsign]
  dsimp only
  rw [unsignedDec?_toDigits he t]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases hc with rfl | rfl | rfl | rfl
  all_goals
    simp only [pure, Rfc8259.numberOf, Option.getD_none, List.append_nil, Rfc8259.digitsValue_eq,
      Nat.ofDigitChars_ten_toDigits]
    by_cases h : n < 0 <;> simp [h] <;> omega

theorem numberOf_decimal (d : Decimal) :
    Rfc8259.numberOf d.negative (Nat.toDigits 10 d.digits) none (some d.exponent) = .decimal d := by
  simp only [Rfc8259.numberOf, Option.getD_none, List.append_nil, Rfc8259.digitsValue_eq,
    Nat.ofDigitChars_ten_toDigits, Option.getD_some, List.length_nil, Int.ofNat_zero, Int.sub_zero]
  by_cases hd : d.digits = 0
  · rw [hd, Decimal.normalize_zero, Decimal.eq_zero d hd]
  · have := Decimal.normalize_of_normal d hd 0
    simp only [Nat.pow_zero, Nat.mul_one, Int.ofNat_zero, Int.sub_zero] at this
    rw [this]

theorem decimal?_decimal (d : Decimal) {c : Char} (hc : c = '\n' ∨ c = ',' ∨ c = ']' ∨ c = '}') (t : List Char) :
    decimal? (decimalText d ++ c :: t) = some (.decimal d, c :: t) := by
  have he : EndsDigits c := by rcases hc with h | h | h | h <;> simp [EndsDigits, h]
  have hsign : sign (decimalText d ++ c :: t) = (d.negative, Nat.toDigits 10 d.digits ++
      'e' :: (minusText (decide (d.exponent < 0)) ++ (Nat.toDigits 10 d.exponent.natAbs ++ c :: t))) := by
    unfold decimalText
    simp only [List.append_assoc, List.cons_append]
    exact sign_minus _ _ _
  have hexp : sign (minusText (decide (d.exponent < 0)) ++ (Nat.toDigits 10 d.exponent.natAbs ++ c :: t)) =
      (decide (d.exponent < 0), Nat.toDigits 10 d.exponent.natAbs ++ c :: t) := sign_minus _ _ _
  unfold decimal?
  rw [hsign]
  dsimp only
  rw [unsignedDec?_toDigits (c := 'e') (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i heq
    exact absurd (List.cons.inj heq).1 (by decide)
  rw [ite_eq_left (by decide)]
  simp only [hexp, digits?_toDigits he t, Option.map_some, Option.bind_some, pure]
  have hq : (if decide (d.exponent < 0) = true then
      -((Rfc8259.digitsValue (Nat.toDigits 10 d.exponent.natAbs) : Nat) : Int)
      else ((Rfc8259.digitsValue (Nat.toDigits 10 d.exponent.natAbs) : Nat) : Int)) = d.exponent := by
    rw [Rfc8259.digitsValue_eq, Nat.ofDigitChars_ten_toDigits]
    by_cases h : d.exponent < 0 <;> simp [h] <;> omega
  rw [hq]
  rw [numberOf_decimal]

theorem EndsDigits.ne {c : Char} (h : EndsDigits c) {x : Char}
    (hx : x = '-' ∨ x = ':' ∨ x = 'x' ∨ x = 'o' ∨ x = 'b') : c ≠ x := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- No full date starts with digits and a character after them that is neither a digit nor `-`. -/
theorem fullDate?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hm : x ≠ '-') (ds : List Char)
    (hd : ∀ y ∈ ds, y.isDigit = true) : fullDate? (ds ++ x :: t) = none := by
  rw [fullDate?.eq_def]
  split
  · rename_i y₁ y₂ y₃ y₄ m₁ m₂ d₁ d₂ r heq
    have hy : decimalDigits? [y₁, y₂, y₃, y₄] = none := by
      match ds, hd, heq with
      | [], _, heq =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, -, rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_, _, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, -, -, rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_, _, _, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact absurd heq.2.2.2.2.1 hm
      | _ :: _ :: _ :: _ :: f :: _, hd, heq =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have hf := hd f (by simp)
        rw [heq.2.2.2.2.1] at hf
        exact absurd hf (by decide)
    simp [hy]
  · rfl

/-- No partial time starts with digits and a character after them that is neither a digit nor `:`. -/
theorem partialTime?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hc : x ≠ ':') (ds : List Char)
    (hd : ∀ y ∈ ds, y.isDigit = true) : partialTime? (ds ++ x :: t) = none := by
  rw [partialTime?.eq_def]
  split
  · rename_i h₁ h₂ m₁ m₂ r heq
    have hh : decimalDigits? [h₁, h₂] = none := by
      match ds, hd, heq with
      | [], _, heq =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        simp [decimalDigits?, hx]
      | [_, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        exact absurd heq.2.2.1 hc
      | _ :: _ :: f :: _, hd, heq =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have hf := hd f (by simp)
        rw [heq.2.2.1] at hf
        exact absurd hf (by decide)
    simp [hh]
  · rfl

theorem dateTime?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hm : x ≠ '-') (hc : x ≠ ':')
    (ds : List Char) (hd : ∀ y ∈ ds, y.isDigit = true) : dateTime? (ds ++ x :: t) = none := by
  unfold dateTime?
  rw [fullDate?_digits t hx hm ds hd]
  simp [partialTime?_digits t hx hc ds hd]

theorem prefixed?_toDigits {x : Char} (t : List Char) (h1 : x ≠ 'x') (h2 : x ≠ 'o') (h3 : x ≠ 'b') (m : Nat) :
    prefixed? (Nat.toDigits 10 m ++ x :: t) = none := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.toDigits_zero, List.singleton_append, prefixed?.eq_def]
    split <;> simp_all
  · obtain ⟨y, ds, hy⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    have h0 := toDigits_head?_ne_zero m hm
    rw [hy] at h0 ⊢
    have hy0 : y ≠ '0' := fun e => h0 (by rw [e]; rfl)
    rw [List.cons_append, prefixed?.eq_def]
    split <;> simp_all

theorem string?_cons {c : Char} (h1 : c ≠ '"') (h2 : c ≠ '\'') (r : List Char) : string? (c :: r) = none := by
  rw [string?.eq_def]
  split <;> simp_all

/-- Digits that start no date, time, or hexadecimal, octal or binary integer start a number. -/
theorem scalar?_digit {y : Char} {r : List Char} (hy : y.isDigit = true) (hd : dateTime? (y :: r) = none)
    (hp : prefixed? (y :: r) = none) : scalar? (y :: r) = decimal? (y :: r) := by
  have hne : ∀ x : Char, x.isDigit = false → y ≠ x := fun x hx e => by rw [e, hx] at hy; cases hy
  have ht := hne 't' (by decide)
  have hf := hne 'f' (by decide)
  rw [scalar?.eq_def, string?_cons (hne _ (by decide)) (hne _ (by decide))]
  clear hne
  split <;> simp_all

theorem scalar?_minusSign (t : List Char) : scalar? ('-' :: t) = decimal? ('-' :: t) := by
  simp [scalar?, string?, dateTime?_none (c := '-') (by decide), prefixed?]

/-- A number as the writer writes it starts a number, not a date, a time, or a hexadecimal, octal or binary
integer. -/
theorem scalar?_minus (b : Bool) (m : Nat) {x : Char} (hx : EndsDigits x) (t : List Char) :
    scalar? (minusText b ++ (Nat.toDigits 10 m ++ x :: t)) =
      decimal? (minusText b ++ (Nat.toDigits 10 m ++ x :: t)) := by
  cases b
  · show scalar? (Nat.toDigits 10 m ++ x :: t) = decimal? (Nat.toDigits 10 m ++ x :: t)
    have hdt := dateTime?_digits t hx.not_digit (hx.ne (Or.inl rfl)) (hx.ne (Or.inr (Or.inl rfl))) _
      (isDigit_toDigits m)
    have hpr := prefixed?_toDigits t (hx.ne (Or.inr (Or.inr (Or.inl rfl))))
      (hx.ne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hx.ne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) m
    obtain ⟨y, ds, hy⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    have hyd := isDigit_toDigits m y (by rw [hy]; exact List.mem_cons_self)
    rw [hy, List.cons_append] at hdt
    rw [hy, List.cons_append] at hpr
    rw [hy, List.cons_append]
    exact scalar?_digit hyd hdt hpr
  · exact scalar?_minusSign _

/-! ### Values -/

theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa using h

theorem wscn_cons {c : Char} (t : List Char) (h1 : wschar c = false) (h2 : c ≠ '\n') (h3 : c ≠ '\r')
    (h4 : c ≠ '#') : wscn (c :: t) = c :: t := by
  rw [wscn.eq_2, ite_eq_right (by simp [h1])]
  split
  · rename_i r hr
    rw [newline?_cons t h2 h3] at hr
    cases hr
  · split
    · rename_i r hr
      rw [comment?_cons t h4] at hr
      cases hr
    · rfl

theorem wscn_space (t : List Char) : wscn (' ' :: t) = wscn t := by
  rw [wscn.eq_2]
  rfl

theorem ws_space (t : List Char) : ws (' ' :: t) = ws t := rfl

/-- A character that starts a value's text, or that ends an array or an inline table or separates its parts: none
is white space, a newline, or `#`. -/
def Starts (c : Char) : Prop :=
  c.isDigit = true ∨ c = 'n' ∨ c = 't' ∨ c = 'f' ∨ c = '-' ∨ c = '"' ∨ c = '[' ∨ c = '{' ∨ c = ']' ∨ c = '}' ∨
    c = ','

theorem digit_not_ws {c : Char} (hc : c.isDigit = true) : wschar c = false ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' := by
  have hne : ∀ x : Char, x.isDigit = false → c ≠ x := fun x hx e => by rw [e, hx] at hc; cases hc
  have h1 := hne ' ' (by decide)
  have h2 := hne '\t' (by decide)
  exact ⟨by simp [wschar, h1, h2], hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩

theorem Starts.not_ws {c : Char} (hc : Starts c) : wschar c = false ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' := by
  rcases hc with hc | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact digit_not_ws hc
  all_goals decide

theorem wscn_starts {c : Char} (hc : Starts c) (t : List Char) : wscn (c :: t) = c :: t :=
  wscn_cons t hc.not_ws.1 hc.not_ws.2.1 hc.not_ws.2.2.1 hc.not_ws.2.2.2

theorem ws_starts {c : Char} (hc : Starts c) (t : List Char) : ws (c :: t) = c :: t := ws_cons t hc.not_ws.1

theorem minusText_head (b : Bool) (m : Nat) (X : List Char) :
    ∃ c t, minusText b ++ (Nat.toDigits 10 m ++ X) = c :: t ∧ Starts c := by
  cases b
  · obtain ⟨y, ds, hy⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    refine ⟨y, ds ++ X, ?_, Or.inl (isDigit_toDigits m y (by rw [hy]; exact List.mem_cons_self))⟩
    show Nat.toDigits 10 m ++ X = _
    rw [hy, List.cons_append]
  · exact ⟨'-', _, rfl, by unfold Starts; decide⟩

theorem valueText_head : (v : Value) → ∃ c t, valueText v = c :: t ∧ Starts c
  | .null => ⟨_, _, rfl, by unfold Starts; decide⟩
  | .boolean true => ⟨_, _, rfl, by unfold Starts; decide⟩
  | .boolean false => ⟨_, _, rfl, by unfold Starts; decide⟩
  | .integer n => by
    obtain ⟨c, t, h, hc⟩ := minusText_head (decide (n < 0)) n.natAbs []
    rw [List.append_nil] at h
    exact ⟨c, t, h, hc⟩
  | .decimal d => minusText_head d.negative d.digits _
  | .string _ => ⟨_, _, rfl, by unfold Starts; decide⟩
  | .array ⟨_⟩ => ⟨_, _, rfl, by unfold Starts; decide⟩
  | .table ⟨_⟩ => ⟨_, _, rfl, by unfold Starts; decide⟩

theorem itemsText_head : (items : List Value) → ∃ c t, itemsText items = c :: t ∧ Starts c
  | [] => ⟨_, _, rfl, by unfold Starts; decide⟩
  | [v] => by
    obtain ⟨c, t, h, hc⟩ := valueText_head v
    exact ⟨c, t ++ [']'], by rw [itemsText, h, List.cons_append], hc⟩
  | v :: w :: more => by
    obtain ⟨c, t, h, hc⟩ := valueText_head v
    refine ⟨c, t ++ (',' :: ' ' :: itemsText (w :: more)), ?_, hc⟩
    show valueText v ++ (',' :: ' ' :: itemsText (w :: more)) = _
    rw [h, List.cons_append]

theorem membersText_head : (members : List (String × Value)) → ∃ c t, membersText members = c :: t ∧ Starts c
  | [] => ⟨_, _, rfl, by unfold Starts; decide⟩
  | [_] => ⟨_, _, rfl, by unfold Starts; decide⟩
  | _ :: _ :: _ => ⟨_, _, rfl, by unfold Starts; decide⟩

theorem wscn_head {s : List Char} (h : ∃ c t, s = c :: t ∧ Starts c) (rest : List Char) :
    wscn (s ++ rest) = s ++ rest := by
  obtain ⟨c, t, rfl, hc⟩ := h
  exact wscn_starts hc _

theorem ws_head {s : List Char} (h : ∃ c t, s = c :: t ∧ Starts c) (rest : List Char) :
    ws (s ++ rest) = s ++ rest := by
  obtain ⟨c, t, rfl, hc⟩ := h
  exact ws_starts hc _

theorem scalar?_integer (n : Int) {rest : List Char} (hr : Follows rest) :
    scalar? (integerText n ++ rest) = some (.integer n, rest) := by
  obtain ⟨c, t, rfl, hc⟩ := hr
  have he : EndsDigits c := by rcases hc with h | h | h | h <;> simp [EndsDigits, h]
  rw [← decimal?_integer n hc t]
  unfold integerText
  rw [List.append_assoc]
  exact scalar?_minus _ _ he t

theorem scalar?_decimal (d : Decimal) {rest : List Char} (hr : Follows rest) :
    scalar? (decimalText d ++ rest) = some (.decimal d, rest) := by
  obtain ⟨c, t, rfl, hc⟩ := hr
  rw [← decimal?_decimal d hc t]
  unfold decimalText
  simp only [List.append_assoc, List.cons_append]
  exact scalar?_minus _ _ (x := 'e') (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _

theorem scalar?_true (rest : List Char) : scalar? ('t' :: 'r' :: 'u' :: 'e' :: rest) = some (.boolean true, rest) := by
  simp [scalar?, string?]

theorem scalar?_false (rest : List Char) :
    scalar? ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) = some (.boolean false, rest) := by
  simp [scalar?, string?]

theorem simpleKey?_basic (k : String) (r : List Char) : simpleKey? (basicText k ++ r) = some (k, r) := by
  unfold basicText
  rw [List.cons_append, List.append_assoc, List.singleton_append]
  show (basicString? (k.toList.flatMap escapeChar ++ '"' :: r)).map (fun p => (String.ofList p.1, p.2)) = _
  rw [basicString?_escape]
  simp [String.ofList_toList]

/-- A key/value pair as the writer writes it: the key as a basic string, ` = `, and the value. -/
theorem keyVal_pair {k : String} {v : Value} {rest : List Char} (hV : Val (valueText v ++ rest) v rest) :
    KeyVal (basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ rest))) ([k], v) rest := by
  refine .mk (t := ' ' :: '=' :: ' ' :: (valueText v ++ rest)) (u := ' ' :: (valueText v ++ rest))
    (.simple (simpleKey?_basic k _) (by rw [ws_space]; simp [ws, wschar])) (by rw [ws_space]; rfl) ?_
  rw [ws_space, ws_head (valueText_head v)]
  exact hV

theorem follows_close (rest : List Char) : Follows (']' :: rest) := ⟨_, _, rfl, Or.inr (Or.inr (Or.inl rfl))⟩

theorem follows_brace (rest : List Char) : Follows ('}' :: rest) := ⟨_, _, rfl, Or.inr (Or.inr (Or.inr rfl))⟩

theorem follows_comma (rest : List Char) : Follows (',' :: rest) := ⟨_, _, rfl, Or.inr (Or.inl rfl)⟩

theorem follows_newline (rest : List Char) : Follows ('\n' :: rest) := ⟨_, _, rfl, Or.inl rfl⟩

theorem lookup_none_of_nodup {β : Type} {acc : List (String × Node)} {k : String} {v : β} {rest : List (String × β)}
    (hd : (acc.map (·.1) ++ ((k, v) :: rest).map (·.1)).Nodup) : acc.lookup k = none :=
  lookup_eq_none_iff.mpr fun p hp hpk =>
    (List.nodup_append.mp hd).2.2 p.1 (List.mem_map_of_mem hp) k (by simp) hpk

theorem nodup_step {β : Type} {acc : List (String × Node)} {k : String} {v : β} {n : Node}
    {rest : List (String × β)} (hd : (acc.map (·.1) ++ ((k, v) :: rest).map (·.1)).Nodup) :
    ((acc ++ [(k, n)]).map (·.1) ++ rest.map (·.1)).Nodup := by
  have e : (acc ++ [(k, n)]).map (·.1) ++ rest.map (·.1) = acc.map (·.1) ++ ((k, v) :: rest).map (·.1) := by simp
  rw [e]
  exact hd

theorem foldlM_put_singles (n : Nat) : ∀ (l : List (String × Value)) (acc : List (String × Node)),
    (acc.map (·.1) ++ l.map (·.1)).Nodup →
    (l.map fun p => ([p.1], p.2)).foldlM (fun ms kv => put n ms kv.1 kv.2) acc =
      some (acc ++ l.map fun p => (p.1, Node.value p.2))
  | [], acc, _ => by simp
  | (k, v) :: rest, acc, hd => by
    have hput : put n acc [k] v = some (acc ++ [(k, Node.value v)]) := by
      simp [put, lookup_none_of_nodup hd]
    simp only [List.map_cons, List.foldlM_cons, hput, Option.bind_eq_bind, Option.bind_some]
    rw [foldlM_put_singles n rest _ (nodup_step hd)]
    simp

theorem membersValue_singles : ∀ l : List (String × Value),
    Node.membersValue (l.map fun p => (p.1, Node.value p.2)) = l
  | [] => rfl
  | (k, v) :: rest => congrArg ((k, v) :: ·) (membersValue_singles rest)

theorem inlineTable_members (members : List (String × Value)) (hd : (members.map (·.1)).Nodup) :
    inlineTable (members.map fun p => ([p.1], p.2)) = some (.table ⟨members⟩) := by
  unfold inlineTable
  rw [foldlM_put_singles 0 members [] (by simpa using hd)]
  simp only [List.nil_append, Option.map_some]
  show some (Value.table (Node.membersValue _).toArray) = _
  rw [membersValue_singles]

mutual

/-- The text of a valid value with no null in it holds the value, before a newline, a comma, `]` or `}`. -/
theorem val_valueText : (v : Value) → v.Valid → noNull v = true → ∀ rest, Follows rest →
    Val (valueText v ++ rest) v rest
  | .null, _, hn, _, _ => absurd hn (by decide)
  | .boolean true, _, _, rest, _ => .scalar (scalar?_true rest)
  | .boolean false, _, _, rest, _ => .scalar (scalar?_false rest)
  | .integer n, _, _, _, hr => .scalar (scalar?_integer n hr)
  | .decimal d, _, _, _, hr => .scalar (scalar?_decimal d hr)
  | .string s, _, _, _, hr => .scalar (scalar?_string s hr)
  | .array ⟨items⟩, hv, hn, rest, _ => by
    refine Val.array (s := itemsText items ++ rest) (xs := items) ?_
    rw [wscn_head (itemsText_head items)]
    exact values_itemsText items hv hn rest
  | .table ⟨members⟩, hv, hn, rest, _ => by
    have hv' := and_true_split hv
    refine Val.inlineTable (s := membersText members ++ rest) ?_
      (inlineTable_members members (nodup_of_increase hv'.1))
    rw [wscn_head (membersText_head members)]
    exact keyVals_membersText members hv'.2 hn rest

/-- The text of an array's items holds them, and `]` after them. -/
theorem values_itemsText : (items : List Value) → itemsValid items = true → itemsNoNull items = true → ∀ rest,
    Values (itemsText items ++ rest) items rest
  | [], _, _, _ => .nil
  | [v], hv, hn, rest => by
    have hv' := and_true_split hv
    have hn' := and_true_split hn
    show Values ((valueText v ++ [']']) ++ rest) [v] rest
    rw [List.append_assoc, List.singleton_append]
    exact .last (val_valueText v hv'.1 hn'.1 _ (follows_close rest)) (wscn_starts (by unfold Starts; decide) rest)
  | v :: w :: more, hv, hn, rest => by
    have hv' := and_true_split hv
    have hn' := and_true_split hn
    show Values ((valueText v ++ (',' :: ' ' :: itemsText (w :: more))) ++ rest) (v :: w :: more) rest
    rw [List.append_assoc, List.cons_append, List.cons_append]
    refine .cons (val_valueText v hv'.1 hn'.1 _ (follows_comma _)) (wscn_starts (by unfold Starts; decide) _) ?_
    rw [wscn_space, wscn_head (itemsText_head (w :: more))]
    exact values_itemsText (w :: more) hv'.2 hn'.2 rest

/-- The text of an inline table's members holds them, each a key/value pair of one key, and `}` after them. -/
theorem keyVals_membersText : (members : List (String × Value)) → membersValid members = true →
    membersNoNull members = true → ∀ rest,
    KeyVals (membersText members ++ rest) (members.map fun p => ([p.1], p.2)) rest
  | [], _, _, _ => .nil
  | [(k, v)], hv, hn, rest => by
    have hv' := and_true_split hv
    have hn' := and_true_split hn
    show KeyVals ((basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ ['}']))) ++ rest) [([k], v)] rest
    rw [List.append_assoc, List.cons_append, List.cons_append, List.cons_append, List.append_assoc,
      List.singleton_append]
    exact .last (keyVal_pair (val_valueText v hv'.1 hn'.1 _ (follows_brace rest)))
      (wscn_starts (by unfold Starts; decide) rest)
  | (k, v) :: (k', v') :: more, hv, hn, rest => by
    have hv' := and_true_split hv
    have hn' := and_true_split hn
    show KeyVals ((basicText k ++ (' ' :: '=' :: ' ' :: (valueText v ++ (',' :: ' ' ::
      membersText ((k', v') :: more))))) ++ rest) (([k], v) :: ((k', v') :: more).map fun p => ([p.1], p.2)) rest
    rw [List.append_assoc, List.cons_append, List.cons_append, List.cons_append, List.append_assoc,
      List.cons_append, List.cons_append]
    refine .cons (keyVal_pair (val_valueText v hv'.1 hn'.1 _ (follows_comma _)))
      (wscn_starts (by unfold Starts; decide) _) ?_
    rw [wscn_space, wscn_head (membersText_head ((k', v') :: more))]
    exact keyVals_membersText ((k', v') :: more) hv'.2 hn'.2 rest

end

/-! ### Tables -/

theorem expressions_tableText : ∀ (l : List (String × Value)), membersValid l = true → membersNoNull l = true →
    Expressions (tableText l) (l.map fun p => .keyval [p.1] p.2)
  | [], _, _ => .nil
  | (k, v) :: rest, hv, hn => by
    have hv' := and_true_split hv
    have hn' := and_true_split hn
    have hk := keyVal_pair (k := k) (val_valueText v hv'.1 hn'.1 _ (follows_newline (tableText rest)))
    have hw : ws (tableText ((k, v) :: rest)) = tableText ((k, v) :: rest) :=
      ws_starts (c := '"') (by unfold Starts; decide) _
    refine Expressions.keyval (t := '\n' :: tableText rest) ?_ rfl (expressions_tableText rest hv'.2 hn'.2)
    rw [hw]
    exact hk

theorem foldlM_step_singles : ∀ (l : List (String × Value)) (root : List (String × Node)),
    (root.map (·.1) ++ l.map (·.1)).Nodup →
    (l.map fun p => Expression.keyval [p.1] p.2).foldlM State.step ⟨root, [], 0⟩ =
      some ⟨root ++ l.map fun p => (p.1, Node.value p.2), [], 0⟩
  | [], root, _ => by simp
  | (k, v) :: rest, root, hd => by
    have hstep : State.step ⟨root, [], 0⟩ (.keyval [k] v) = some ⟨root ++ [(k, Node.value v)], [], 0⟩ := by
      simp [State.step, within, put, lookup_none_of_nodup hd]
    simp only [List.map_cons, List.foldlM_cons, hstep, Option.bind_eq_bind, Option.bind_some]
    rw [foldlM_step_singles rest _ (nodup_step hd)]
    simp

/-- The lines of a valid table with no null in it hold the table. -/
theorem text_tableText {l : List (String × Value)} (hv : (Value.table ⟨l⟩).Valid)
    (hn : noNull (.table ⟨l⟩) = true) : Text (tableText l) (.table ⟨l⟩) := by
  have hv' := and_true_split hv
  refine ⟨_, expressions_tableText l hv'.2 hn, ?_⟩
  unfold build
  rw [foldlM_step_singles l [] (by simpa using nodup_of_increase hv'.1)]
  simp only [List.nil_append, Option.map_some]
  show some (Value.table (Node.membersValue _).toArray).sorted = _
  rw [membersValue_singles]
  exact congrArg some (sorted_of_valid _ hv)

/-- The text that the writer writes for a valid table with no null in it holds the table. -/
theorem holds_write (ms : Array (String × Value)) (hv : (Value.table ms).Valid) (hn : noNull (.table ms) = true) :
    Holds (write ms).toUTF8 (.table ms) := by
  obtain ⟨l⟩ := ms
  refine ⟨write ⟨l⟩, Utf8.fromUTF8?_eq_some_iff.mpr (Utf8.toList_toUTF8 _), ?_⟩
  unfold write
  rw [String.toList_ofList]
  exact text_tableText hv hn

/-! ### The values that bytes read as -/

theorem read_values (maxDepth : Nat) (v : Value) :
    (∃ b, read maxDepth b = .ok v) ↔ (∃ ms, v = .table ms) ∧ v.Valid ∧ noNull v = true ∧ v.depth ≤ maxDepth := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨⟨s, -, ht⟩, hd⟩ := (read_text maxDepth b v).mp hb
    obtain ⟨hms, hv, hn⟩ := ht.clean
    exact ⟨hms, hv, hn, hd⟩
  · rintro ⟨⟨ms, rfl⟩, hv, hn, hd⟩
    exact ⟨(write ms).toUTF8, (read_text maxDepth _ _).mpr ⟨holds_write ms hv hn, hd⟩⟩

/-! ### Kills of read_values -/

/-- read_values rejects a reader that reads everything as the empty table, which is deeper than the bound 0. -/
theorem read_values_rejects_empty : kill% read_values (read := fun _ _ => .ok (.table #[])) := by
  intro h
  have := ((h 0 (.table #[])).mp ⟨ByteArray.empty, rfl⟩).2.2.2
  exact absurd this (by decide)

/-- read_values rejects ExactJSON's reader of JSON, which reads `1` as an integer, which is not a table. -/
theorem read_values_rejects_json : kill% read_values (read := Value.read) := by
  intro h
  obtain ⟨⟨ms, hms⟩, -⟩ := (h 0 (.integer 1)).mp ⟨⟨#[49]⟩, read_one 0⟩
  cases hms

end ExactJSON.TOML

end
