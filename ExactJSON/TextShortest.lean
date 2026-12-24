module

public import ExactJSON.GrammarLaws
public import ExactJSON.Printable
public import ExactJSON.NumberShortest

public section

namespace ExactJSON

open Rfc8259

variable {number : Decimal → String} {size : Char → Nat}

private def cost (size : Char → Nat) (cs : List Char) : Nat := (cs.map size).sum

private theorem cost_nil : cost size [] = 0 := rfl

private theorem cost_cons (c : Char) (cs : List Char) : cost size (c :: cs) = size c + cost size cs := rfl

private theorem cost_append (a b : List Char) : cost size (a ++ b) = cost size a + cost size b := by
  simp [cost]

private structure Measure (number : Decimal → String) (size : Char → Nat) : Prop where
  ascii : ∀ c : Char, c.toNat < 0x80 → size c = 1
  max : ∀ c : Char, size c ≤ 6
  spells : Spells number
  short : ∀ (d : Decimal) (cs : List Char), Number cs (.decimal d) → (number d).length ≤ cs.length

private theorem cost_ascii (m : Measure number size) {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 0x80) :
    cost size cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cost_cons, m.ascii c (h c (by simp)), ih fun x hx => h x (by simp [hx]), List.length_cons]
    omega

private theorem cost_one (cs : List Char) : cost (fun _ => 1) cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cost_cons, ih, List.length_cons]
    omega

private theorem cost_literal (m : Measure number size) {cs : List Char} {n : Nat}
    (h : (∀ c ∈ cs, c.toNat < 0x80) ∧ cs.length ≤ n) : cost size cs ≤ n := by
  rw [cost_ascii m h.1]
  exact h.2

private theorem hexChar_ascii : ∀ n, n < 16 → (hexChar n).toNat < 0x80 := by decide

private theorem escapeChar_cases (c : Char) :
    (escapeChar c).toList = [c] ∨
      ((∀ x ∈ (escapeChar c).toList, x.toNat < 0x80) ∧ (escapeChar c).toList.length ≤ 6) := by
  unfold escapeChar
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · exact .inr (by decide)
  split
  · refine .inr ?_
    simp only [String.toList_append, Char.toString, String.toList_singleton, show "\\u".toList = ['\\', 'u'] from rfl,
      List.cons_append, List.nil_append]
    refine ⟨fun x hx => ?_, Nat.le_refl _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    all_goals exact hexChar_ascii _ (Nat.mod_lt _ (by decide))
  · exact .inl (by simp only [Char.toString, String.toList_singleton])

private theorem escapeChar_cost (m : Measure number size) (c : Char) : cost size (escapeChar c).toList ≤ 6 := by
  rcases escapeChar_cases c with h | h
  · rw [h, cost_cons, cost_nil]
    exact m.max c
  · exact cost_literal m h

private theorem escapeChar_raw {c : Char} (h1 : 0x20 ≤ c.toNat) (h2 : c ≠ '"') (h3 : c ≠ '\\')
    (h4 : mustEscape c = false) : (escapeChar c).toList = [c] := by
  have ne : ∀ x : Char, x.toNat < 0x20 → c ≠ x := fun x hx h => by
    subst h
    omega
  rw [escapeChar, ite_eq_right h2, ite_eq_right h3, ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right (by simp [h4])]
  simp only [Char.toString, String.toList_singleton]

private theorem unescape_ascii {e c : Char} (h : unescape? e = some c) : e.toNat < 0x80 := by
  unfold unescape? at h
  split at h <;> first | decide | cases h

private theorem escape_cost (m : Measure number size) {e c : Char} (h : unescape? e = some c) :
    cost size (escapeChar c).toList ≤ size '\\' + size e := by
  rw [m.ascii '\\' (by decide), m.ascii e (unescape_ascii h)]
  unfold unescape? at h
  split at h <;> first
    | (cases h; exact cost_literal m (by decide))
    | (cases h
       rw [escapeChar_raw (by decide) (by decide) (by decide) (by decide), cost_cons, cost_nil, m.ascii _ (by decide)])
    | cases h

private theorem hexValue_ascii {c : Char} {n : Nat} (h : hexValue? c = some n) : c.toNat < 0x80 := by
  apply Decidable.byContradiction
  intro hc
  have above : ∀ x : Char, x.toNat < 0x80 → ¬c ≤ x := fun x hx hle =>
    hc (Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp (Char.le_def.mp hle)) hx)
  simp [hexValue?, above '9' (by decide), above 'f' (by decide), above 'F' (by decide)] at h

private theorem hex4_ascii {a b c d : Char} {u : Nat} (h : hex4? a b c d = some u) :
    a.toNat < 0x80 ∧ b.toNat < 0x80 ∧ c.toNat < 0x80 ∧ d.toNat < 0x80 := by
  unfold hex4? at h
  cases ha : hexValue? a with
  | none => simp [ha] at h
  | some _ =>
    cases hb : hexValue? b with
    | none => simp [ha, hb] at h
    | some _ =>
      cases hc : hexValue? c with
      | none => simp [ha, hb, hc] at h
      | some _ =>
        cases hd : hexValue? d with
        | none => simp [ha, hb, hc, hd] at h
        | some _ => exact ⟨hexValue_ascii ha, hexValue_ascii hb, hexValue_ascii hc, hexValue_ascii hd⟩

private theorem chars_cost (m : Measure number size) : ∀ {t held : List Char}, Chars t held →
    (∀ c ∈ t, mustEscape c = false) → cost size (escapeList held) ≤ cost size t
  | _, _, .nil, _ => Nat.le_refl _
  | _, _, .plain (c := c) h1 h2 h3 ht, hp => by
    have ih := chars_cost m ht fun x hx => hp x (by simp [hx])
    rw [escapeList_cons, cost_append, escapeChar_raw h1 h2 h3 (hp c (by simp))]
    simp only [cost_cons, cost_nil]
    omega
  | _, _, .escape he ht, hp => by
    have ih := chars_cost m ht fun x hx => hp x (by simp [hx])
    have := escape_cost m he
    rw [escapeList_cons, cost_append]
    simp only [cost_cons]
    omega
  | _, _, .unicode (u := u) hx _ ht, hp => by
    have ih := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc, hd⟩ := hex4_ascii hx
    have := escapeChar_cost m (Char.ofNat u)
    rw [escapeList_cons, cost_append]
    simp only [cost_cons]
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc, m.ascii _ hd]
    omega
  | _, _, .surrogates (high := high) (low := low) hx _ _ hy _ _ ht, hp => by
    have ih := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc, hd⟩ := hex4_ascii hx
    obtain ⟨he, hf, hg, hh⟩ := hex4_ascii hy
    have := escapeChar_cost m (Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00)))
    rw [escapeList_cons, cost_append]
    simp only [cost_cons]
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc, m.ascii _ hd,
      m.ascii _ he, m.ascii _ hf, m.ascii _ hg, m.ascii _ hh]
    omega

private theorem str_cost (m : Measure number size) {cs : List Char} {s : String} (h : Str cs s)
    (hp : ∀ c ∈ cs, mustEscape c = false) : cost size ('"' :: (escapeList s.toList ++ ['"'])) ≤ cost size cs := by
  obtain ⟨t, held, rfl, hc, rfl⟩ := h
  have := chars_cost m hc fun x hx => hp x (by simp [hx])
  rw [String.toList_ofList]
  simp only [cost_cons, cost_append, cost_nil]
  omega

private theorem numberChar_ascii {c : Char} (h : isNumberChar c = true) : c.toNat < 0x80 := by
  simp only [isNumberChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | rfl) | rfl) | rfl) | rfl) | rfl
  · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h.2) (by decide)
  all_goals decide

private theorem number_kind {cs : List Char} {v : Value} (h : Number cs v) :
    (∃ n, v = .integer n) ∨ ∃ d, v = .decimal d := by
  obtain ⟨_, _, _, _, fraction, exponent, -, -, -, -, rfl⟩ := h
  cases fraction <;> cases exponent
  · exact .inl ⟨_, rfl⟩
  all_goals exact .inr ⟨_, rfl⟩

private theorem number_cost (m : Measure number size) {cs : List Char} {v : Value} (h : Number cs v) :
    cost size (writeWith number v).toList ≤ cost size cs := by
  rw [cost_ascii m fun c hc => numberChar_ascii (number_chars h c hc)]
  obtain ⟨n, rfl⟩ | ⟨d, rfl⟩ := number_kind h
  · rw [Value.text_integer, cost_ascii m fun c hc => numberChar_ascii (number_chars (integer_number n) c hc),
      String.length_toList]
    exact integer_shortest h
  · rw [Value.text_decimal, cost_ascii m fun c hc => numberChar_ascii (number_chars (m.spells d) c hc),
      String.length_toList]
    exact m.short d cs h

private theorem itemsText_cost (v : Value) (vs : List Value) :
    cost size (Value.itemsText number (v :: vs)) ≤
      cost size (writeWith number v).toList + size ',' + cost size (Value.itemsText number vs) := by
  cases vs with
  | nil =>
    rw [Value.itemsText_singleton]
    omega
  | cons w rest =>
    rw [Value.itemsText_cons, cost_append, cost_cons]
    omega

private theorem membersText_sum : ∀ (p : String × Value) (ms : List (String × Value)),
    cost size (Value.membersText number (p :: ms)) + size ',' =
      ((p :: ms).map fun q => cost size (Value.memberText number q.1 q.2) + size ',').sum
  | (k, v), [] => by simp [Value.membersText_singleton]
  | (k, v), q :: ms => by
    rw [Value.membersText_cons, cost_append, cost_cons, List.map_cons, List.sum_cons, ← membersText_sum q ms]
    dsimp only
    omega

private theorem membersText_perm {a b : List (String × Value)} (h : a.Perm b) :
    cost size (Value.membersText number a) = cost size (Value.membersText number b) := by
  cases a with
  | nil => rw [h.nil_eq]
  | cons p a =>
    cases b with
    | nil => exact absurd h.eq_nil (by simp)
    | cons q b =>
      have h1 := membersText_sum (number := number) (size := size) p a
      have h2 := membersText_sum (number := number) (size := size) q b
      have := (h.map fun q => cost size (Value.memberText number q.1 q.2) + size ',').sum_nat
      omega

private theorem membersText_cost (k : String) (v : Value) (ms : List (String × Value)) :
    cost size (Value.membersText number ((k, v) :: ms)) ≤
      cost size (Value.memberText number k v) + size ',' + cost size (Value.membersText number ms) := by
  cases ms with
  | nil =>
    rw [Value.membersText_singleton]
    omega
  | cons q rest =>
    rw [Value.membersText_cons, cost_append, cost_cons]
    omega

private theorem member_cost (m : Measure number size) {k : List Char} {key : String} {v : Value} {text : Nat}
    (hk : Str k key) (hp : ∀ c ∈ k, mustEscape c = false) (hv : cost size (writeWith number v).toList ≤ text) :
    cost size (Value.memberText number key v) ≤ cost size k + size ':' + text := by
  have := str_cost m hk hp
  simp only [Value.memberText, cost_cons, cost_append, cost_nil] at this ⊢
  omega

mutual

private theorem val_cost (m : Measure number size) : ∀ {cs : List Char} {v : Value}, Val cs v →
    (∀ c ∈ cs, mustEscape c = false) → cost size (writeWith number v).toList ≤ cost size cs
  | _, _, .null, _ => by
    rw [Value.text_null]
    exact Nat.le_refl _
  | _, _, .true, _ => by
    rw [Value.text_boolean]
    exact Nat.le_refl _
  | _, _, .false, _ => by
    rw [Value.text_boolean]
    exact Nat.le_refl _
  | _, _, .number h, _ => number_cost m h
  | _, _, .string h, hp => by
    rw [Value.text_string]
    exact str_cost m h hp
  | _, _, .emptyArray _, _ => by
    rw [Value.text_array, Value.itemsText_nil]
    simp only [cost_cons, cost_append, cost_nil]
    omega
  | _, _, .array _ he _, hp => by
    have := elements_cost m he fun x hx => hp x (by simp [hx])
    rw [Value.text_array]
    simp only [cost_cons, cost_append, cost_nil]
    omega
  | _, _, .emptyTable _, _ => by
    rw [Value.text_table]
    simp only [Members.toList, Value.membersText, cost_cons, cost_append, cost_nil]
    omega
  | _, _, .table _ hm _ hperm, hp => by
    have := pairs_cost m hm fun x hx => hp x (by simp [hx])
    have := membersText_perm (number := number) (size := size) hperm
    rw [Value.text_table]
    simp only [cost_cons, cost_append, cost_nil]
    omega

private theorem elements_cost (m : Measure number size) : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    (∀ c ∈ cs, mustEscape c = false) → cost size (Value.itemsText number vs) ≤ cost size cs
  | _, _, .last h, hp => by
    rw [Value.itemsText_singleton]
    exact val_cost m h hp
  | _, _, .cons (v := v) (vs := vs) hv _ _ hr, hp => by
    have h1 := val_cost m hv fun x hx => hp x (by simp [hx])
    have h2 := elements_cost m hr fun x hx => hp x (by simp [hx])
    have := itemsText_cost (number := number) (size := size) v vs
    simp only [cost_cons, cost_append]
    omega

private theorem pairs_cost (m : Measure number size) : ∀ {cs : List Char} {ms : List (String × Value)}, Pairs cs ms →
    (∀ c ∈ cs, mustEscape c = false) → cost size (Value.membersText number ms) ≤ cost size cs
  | _, _, .last hk _ _ hv, hp => by
    have h1 := member_cost m hk (fun x hx => hp x (by simp [hx])) (val_cost m hv fun x hx => hp x (by simp [hx]))
    rw [Value.membersText_singleton]
    simp only [cost_cons, cost_append]
    omega
  | _, _, .cons (key := key) (v := v) (ms := ms) hk _ _ hv _ _ hr, hp => by
    have h1 := member_cost m hk (fun x hx => hp x (by simp [hx])) (val_cost m hv fun x hx => hp x (by simp [hx]))
    have h2 := pairs_cost m hr fun x hx => hp x (by simp [hx])
    have := membersText_cost (number := number) (size := size) key v ms
    simp only [cost_cons, cost_append]
    omega

end

theorem writeWith_shortest (hnum : Spells number)
    (hshort : ∀ (d : Decimal) (cs : List Char), Rfc8259.Number cs (.decimal d) → (number d).length ≤ cs.length)
    (hascii : ∀ c : Char, c.toNat < 0x80 → size c = 1) (hmax : ∀ c : Char, size c ≤ 6) {cs : List Char} {v : Value}
    (h : Rfc8259.Text cs v) (hp : ∀ c ∈ cs, mustEscape c = false) :
    ((writeWith number v).toList.map size).sum ≤ (cs.map size).sum := by
  obtain ⟨a, b, c, rfl, -, hb, -⟩ := text_iff_strict.mp h
  have := val_cost ⟨hascii, hmax, hnum, hshort⟩ hb fun x hx => hp x (by simp [hx])
  show cost size _ ≤ cost size _
  rw [cost_append, cost_append]
  omega

private theorem utf8ByteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = cost Char.utf8Size l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih, cost_cons]

private theorem utf8ByteSize_eq (s : String) : s.utf8ByteSize = cost Char.utf8Size s.toList := by
  have := utf8ByteSize_ofList s.toList
  rwa [String.ofList_toList] at this

private theorem utf8Size_ascii (c : Char) (h : c.toNat < 0x80) : c.utf8Size = 1 := by
  have small : c.val ≤ 0x7F := UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ h)
  simp [Char.utf8Size, small]

theorem write_shortest {s : String} {v : Value} (h : Rfc8259.Text s.toList v)
    (hp : ∀ c ∈ s.toList, mustEscape c = false) : (write v).utf8ByteSize ≤ s.utf8ByteSize := by
  rw [utf8ByteSize_eq, utf8ByteSize_eq]
  exact writeWith_shortest Decimal.text_spells (fun _ _ => Decimal.text_shortest) utf8Size_ascii
    (fun c => Nat.le_trans c.utf8Size_le_four (by decide)) h hp

theorem write_length_le {s : String} {v : Value} (h : Rfc8259.Text s.toList v)
    (hp : ∀ c ∈ s.toList, mustEscape c = false) : (write v).length ≤ s.length := by
  have := writeWith_shortest (size := fun _ => 1) Decimal.text_spells (fun _ _ => Decimal.text_shortest)
    (fun _ _ => rfl) (fun _ => by decide) h hp
  rw [← String.length_toList, ← String.length_toList, ← cost_one, ← cost_one]
  exact this

private def mark (c : Char) : Nat := if c.isUpper then 1 else 0

private theorem cost_mark (cs : List Char) : cost mark cs = cs.countP Char.isUpper := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [cost_cons, ih, List.countP_cons, mark, Nat.add_comm]

private theorem cost_zero {l : List Char} (h : ∀ c ∈ l, size c = 0) : cost size l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [cost_cons, h c (by simp), ih fun x hx => h x (by simp [hx])]

private theorem mark_lower {l : List Char} (h : ∀ c ∈ l, c.isUpper = false) : cost mark l = 0 :=
  cost_zero fun c hc => by simp [mark, h c hc]

private theorem upper_bounds {c : Char} (h : c.isUpper = true) : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  simp only [Char.isUpper, decide_eq_true_eq] at h
  exact ⟨Nat.le_trans (by decide) (UInt32.le_iff_toNat_le.mp h.1),
    Nat.le_trans (UInt32.le_iff_toNat_le.mp h.2) (by decide)⟩

private theorem digit_lower {c : Char} (h : c.isDigit = true) : c.isUpper = false := by
  cases hu : c.isUpper with
  | false => rfl
  | true =>
    have h1 := upper_bounds hu
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd (Nat.le_trans h1.1 (UInt32.le_iff_toNat_le.mp h.2)) (by decide)

private theorem upper_raw {c : Char} (h : c.isUpper = true) : (escapeChar c).toList = [c] := by
  have hb := upper_bounds h
  refine escapeChar_raw (by omega) ?_ ?_ ?_
  · rintro rfl
    exact absurd hb.1 (by decide)
  · rintro rfl
    exact absurd hb.2 (by decide)
  · have e1 : decide (c.toNat < 0x20) = false := decide_eq_false (by omega)
    have e2 : decide (0x7F ≤ c.toNat) = false := decide_eq_false (by omega)
    have e3 : (c.toNat == 0x2028) = false := beq_false_of_ne (by omega)
    have e4 : (c.toNat == 0x2029) = false := beq_false_of_ne (by omega)
    rw [mustEscape, e1, e2, e3, e4]
    rfl

private theorem escapeChar_mark (c : Char) : cost mark (escapeChar c).toList ≤ mark c := by
  by_cases hc : c.isUpper = true
  · rw [upper_raw hc, cost_cons, cost_nil]
    exact Nat.le_refl _
  · have : cost mark (escapeChar c).toList = 0 := mark_lower fun x hx => by
      cases hu : x.isUpper with
      | false => rfl
      | true => exact absurd (escapeChar_upper hx hu ▸ hu) hc
    omega

private theorem unescape_lower {e c : Char} (h : unescape? e = some c) : c.isUpper = false := by
  unfold unescape? at h
  split at h <;> first | (cases h; decide) | cases h

private theorem chars_upper (m : Measure number size) : ∀ {t held : List Char}, Chars t held →
    (∀ c ∈ t, mustEscape c = false) → cost size t ≤ cost size (escapeList held) →
    cost mark (escapeList held) ≤ cost mark t
  | _, _, .nil, _, _ => Nat.le_refl _
  | _, _, .plain (c := c) h1 h2 h3 ht, hp, hle => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    rw [escapeList_cons, cost_append, escapeChar_raw h1 h2 h3 (hp c (by simp))] at hle ⊢
    simp only [cost_cons, cost_nil] at hle ⊢
    have ih := chars_upper m ht (fun x hx => hp x (by simp [hx])) (by omega)
    omega
  | _, _, .escape (c := c) he ht, hp, hle => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    have he1 := escape_cost m he
    have hm := escapeChar_mark c
    have hl : mark c = 0 := by simp [mark, unescape_lower he]
    rw [escapeList_cons, cost_append] at hle ⊢
    simp only [cost_cons] at hle ⊢
    have ih := chars_upper m ht (fun x hx => hp x (by simp [hx])) (by omega)
    omega
  | _, _, .unicode (u := u) hx _ ht, hp, hle => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc', hd⟩ := hex4_ascii hx
    have hcost := escapeChar_cost m (Char.ofNat u)
    have hm := escapeChar_mark (Char.ofNat u)
    rw [escapeList_cons, cost_append] at hle ⊢
    simp only [cost_cons] at hle ⊢
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc',
      m.ascii _ hd] at hle
    have ih := chars_upper m ht (fun x hx => hp x (by simp [hx])) (by omega)
    by_cases hu : (Char.ofNat u).isUpper = true
    · have hb' := upper_bounds hu
      rw [upper_raw hu, cost_cons, cost_nil, m.ascii _ (by omega)] at hle
      omega
    · have hl : mark (Char.ofNat u) = 0 := by simp [mark, hu]
      omega
  | _, _, .surrogates (high := high) (low := low) hx _ _ hy _ _ ht, hp, hle => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc', hd⟩ := hex4_ascii hx
    obtain ⟨he, hf, hg, hh⟩ := hex4_ascii hy
    have hcost := escapeChar_cost m (Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00)))
    rw [escapeList_cons, cost_append] at hle
    simp only [cost_cons] at hle
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc', m.ascii _ hd,
      m.ascii _ he, m.ascii _ hf, m.ascii _ hg, m.ascii _ hh] at hle
    omega

private theorem str_upper (m : Measure number size) {cs : List Char} {s : String} (h : Str cs s)
    (hp : ∀ c ∈ cs, mustEscape c = false) (hle : cost size cs ≤ cost size ('"' :: (escapeList s.toList ++ ['"']))) :
    cost mark ('"' :: (escapeList s.toList ++ ['"'])) ≤ cost mark cs := by
  obtain ⟨t, held, rfl, hc, rfl⟩ := h
  rw [String.toList_ofList] at hle ⊢
  simp only [cost_cons, cost_append, cost_nil] at hle ⊢
  have := chars_upper m hc (fun x hx => hp x (by simp [hx])) (by omega)
  omega

private theorem int_lower (n : Int) : ∀ c ∈ (toString n).toList, c.isUpper = false := by
  intro c hc
  rw [intToString_toList, List.mem_append] at hc
  rcases hc with hc | hc
  · split at hc
    · cases hc
    · rw [List.mem_singleton.mp hc]
      rfl
  · exact digit_lower (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem number_upper (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false) {cs : List Char}
    {v : Value} (h : Number cs v) : cost mark (writeWith number v).toList = 0 := by
  obtain ⟨n, rfl⟩ | ⟨d, rfl⟩ := number_kind h
  · rw [Value.text_integer]
    exact mark_lower (int_lower n)
  · rw [Value.text_decimal]
    exact mark_lower (hlower d)

private theorem elements_ne_nil {cs : List Char} {vs : List Value} (h : Elements cs vs) : vs ≠ [] := by
  cases h <;> simp

private theorem pairs_ne_nil {cs : List Char} {ms : List (String × Value)} (h : Pairs cs ms) : ms ≠ [] := by
  cases h <;> simp

private theorem itemsText_split (v : Value) {vs : List Value} (h : vs ≠ []) :
    cost size (Value.itemsText number (v :: vs)) =
      cost size (writeWith number v).toList + size ',' + cost size (Value.itemsText number vs) := by
  obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [Value.itemsText_cons, cost_append, cost_cons]
  omega

private theorem membersText_split (k : String) (v : Value) {ms : List (String × Value)} (h : ms ≠ []) :
    cost size (Value.membersText number ((k, v) :: ms)) =
      cost size (Value.memberText number k v) + size ',' + cost size (Value.membersText number ms) := by
  obtain ⟨q, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [Value.membersText_cons, cost_append, cost_cons]
  omega

mutual

private theorem val_upper (m : Measure number size)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false) :
    ∀ {cs : List Char} {v : Value}, Val cs v → (∀ c ∈ cs, mustEscape c = false) →
      cost size cs ≤ cost size (writeWith number v).toList → cost mark (writeWith number v).toList ≤ cost mark cs
  | _, _, .null, _, _ => by
    rw [Value.text_null]
    exact Nat.le_refl _
  | _, _, .true, _, _ => by
    rw [Value.text_boolean]
    exact Nat.le_refl _
  | _, _, .false, _, _ => by
    rw [Value.text_boolean]
    exact Nat.le_refl _
  | _, _, .number h, _, _ => by
    rw [number_upper hlower h]
    exact Nat.zero_le _
  | _, _, .string h, hp, hle => by
    rw [Value.text_string] at hle ⊢
    exact str_upper m h hp hle
  | _, _, .emptyArray _, _, _ => by
    rw [Value.text_array, Value.itemsText_nil]
    simp only [cost_cons, cost_append, cost_nil]
    omega
  | _, _, .array _ he _, hp, hle => by
    have hc := elements_cost m he fun x hx => hp x (by simp [hx])
    rw [Value.text_array] at hle ⊢
    simp only [cost_cons, cost_append, cost_nil] at hle ⊢
    have := elements_upper m hlower he (fun x hx => hp x (by simp [hx])) (by omega)
    omega
  | _, _, .emptyTable _, _, _ => by
    rw [Value.text_table]
    simp only [Members.toList, Value.membersText, cost_cons, cost_append, cost_nil]
    omega
  | _, _, .table _ hm _ hperm, hp, hle => by
    have hc := pairs_cost m hm fun x hx => hp x (by simp [hx])
    have h1 := membersText_perm (number := number) (size := size) hperm
    have h2 := membersText_perm (number := number) (size := mark) hperm
    rw [Value.text_table] at hle ⊢
    simp only [cost_cons, cost_append, cost_nil] at hle ⊢
    have := pairs_upper m hlower hm (fun x hx => hp x (by simp [hx])) (by omega)
    omega

private theorem elements_upper (m : Measure number size)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false) :
    ∀ {cs : List Char} {vs : List Value}, Elements cs vs → (∀ c ∈ cs, mustEscape c = false) →
      cost size cs ≤ cost size (Value.itemsText number vs) → cost mark (Value.itemsText number vs) ≤ cost mark cs
  | _, _, .last h, hp, hle => by
    rw [Value.itemsText_singleton] at hle ⊢
    exact val_upper m hlower h hp hle
  | _, _, .cons (v := v) (vs := vs) hv _ _ hr, hp, hle => by
    have c1 := val_cost m hv fun x hx => hp x (by simp [hx])
    have c2 := elements_cost m hr fun x hx => hp x (by simp [hx])
    have s1 := itemsText_split (number := number) (size := size) v (elements_ne_nil hr)
    have s2 := itemsText_split (number := number) (size := mark) v (elements_ne_nil hr)
    simp only [cost_cons, cost_append] at hle ⊢
    have u1 := val_upper m hlower hv (fun x hx => hp x (by simp [hx])) (by omega)
    have u2 := elements_upper m hlower hr (fun x hx => hp x (by simp [hx])) (by omega)
    omega

private theorem pairs_upper (m : Measure number size)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false) :
    ∀ {cs : List Char} {ms : List (String × Value)}, Pairs cs ms → (∀ c ∈ cs, mustEscape c = false) →
      cost size cs ≤ cost size (Value.membersText number ms) →
      cost mark (Value.membersText number ms) ≤ cost mark cs
  | _, _, .last hk _ _ hv, hp, hle => by
    have c1 := str_cost m hk fun x hx => hp x (by simp [hx])
    have c2 := val_cost m hv fun x hx => hp x (by simp [hx])
    rw [Value.membersText_singleton] at hle ⊢
    simp only [Value.memberText, cost_cons, cost_append, cost_nil] at hle c1 ⊢
    have u1 := str_upper m hk (fun x hx => hp x (by simp [hx])) (by
      simp only [cost_cons, cost_append, cost_nil]
      omega)
    have u2 := val_upper m hlower hv (fun x hx => hp x (by simp [hx])) (by omega)
    simp only [cost_cons, cost_append, cost_nil] at u1
    omega
  | _, _, .cons (key := key) (v := v) hk _ _ hv _ _ hr, hp, hle => by
    have c1 := str_cost m hk fun x hx => hp x (by simp [hx])
    have c2 := val_cost m hv fun x hx => hp x (by simp [hx])
    have c3 := pairs_cost m hr fun x hx => hp x (by simp [hx])
    have s1 := membersText_split (number := number) (size := size) key v (pairs_ne_nil hr)
    have s2 := membersText_split (number := number) (size := mark) key v (pairs_ne_nil hr)
    simp only [Value.memberText, cost_cons, cost_append, cost_nil] at hle c1 s1 s2 ⊢
    have u1 := str_upper m hk (fun x hx => hp x (by simp [hx])) (by
      simp only [cost_cons, cost_append, cost_nil]
      omega)
    have u2 := val_upper m hlower hv (fun x hx => hp x (by simp [hx])) (by omega)
    have u3 := pairs_upper m hlower hr (fun x hx => hp x (by simp [hx])) (by omega)
    simp only [cost_cons, cost_append, cost_nil] at u1
    omega

end

theorem writeWith_upper (hnum : Spells number)
    (hshort : ∀ (d : Decimal) (cs : List Char), Rfc8259.Number cs (.decimal d) → (number d).length ≤ cs.length)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false)
    (hascii : ∀ c : Char, c.toNat < 0x80 → size c = 1) (hmax : ∀ c : Char, size c ≤ 6) {cs : List Char} {v : Value}
    (h : Rfc8259.Text cs v) (hp : ∀ c ∈ cs, mustEscape c = false)
    (hle : (cs.map size).sum ≤ ((writeWith number v).toList.map size).sum) :
    (writeWith number v).toList.countP Char.isUpper ≤ cs.countP Char.isUpper := by
  obtain ⟨a, b, c, rfl, -, hb, -⟩ := text_iff_strict.mp h
  have hle' : cost size (a ++ b ++ c) ≤ cost size (writeWith number v).toList := hle
  rw [cost_append, cost_append] at hle'
  have := val_upper ⟨hascii, hmax, hnum, hshort⟩ hlower hb (fun x hx => hp x (by simp [hx])) (by omega)
  rw [← cost_mark, ← cost_mark, cost_append, cost_append]
  omega

private theorem text_lower (d : Decimal) : ∀ c ∈ d.text.toList, c.isUpper = false := by
  intro c hc
  rcases Decimal.text_chars d c hc with h | rfl | rfl | rfl
  · exact digit_lower h
  all_goals rfl

theorem write_upper {s : String} {v : Value} (h : Rfc8259.Text s.toList v)
    (hp : ∀ c ∈ s.toList, mustEscape c = false) (hle : s.utf8ByteSize ≤ (write v).utf8ByteSize) :
    (write v).toList.countP Char.isUpper ≤ s.toList.countP Char.isUpper := by
  rw [utf8ByteSize_eq, utf8ByteSize_eq] at hle
  exact writeWith_upper Decimal.text_spells (fun _ _ => Decimal.text_shortest) text_lower utf8Size_ascii
    (fun c => Nat.le_trans c.utf8Size_le_four (by decide)) h hp hle

end ExactJSON
