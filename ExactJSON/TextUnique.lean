module

public import ExactJSON.TextShortest
import all ExactJSON.TextShortest
import all ExactJSON.SpecRender

@[expose] public section

namespace ExactJSON

namespace Rfc8259

mutual

inductive ValWith (law : List Char → Value → Prop) (order : List (String × Value) → Prop) :
    List Char → Value → Prop
  | null : ValWith law order ['n', 'u', 'l', 'l'] .null
  | true : ValWith law order ['t', 'r', 'u', 'e'] (.boolean true)
  | false : ValWith law order ['f', 'a', 'l', 's', 'e'] (.boolean false)
  | number {cs : List Char} {v : Value} : Number cs v → law cs v → ValWith law order cs v
  | string {cs : List Char} {s : String} : Str cs s → ValWith law order cs (.string s)
  | emptyArray {w : List Char} : Ws w → ValWith law order ('[' :: w ++ [']']) (.array #[])
  | array {a cs b : List Char} {vs : List Value} : Ws a → ElementsWith law order cs vs → Ws b →
      ValWith law order ('[' :: a ++ cs ++ b ++ [']']) (.array vs.toArray)
  | emptyTable {w : List Char} : Ws w → ValWith law order ('{' :: w ++ ['}']) (.table .nil)
  | table {a cs b : List Char} {ms : List (String × Value)} {t : Members none} : Ws a →
      PairsWith law order cs ms → Ws b → t.toList.Perm ms → order ms →
      ValWith law order ('{' :: a ++ cs ++ b ++ ['}']) (.table t)

inductive ElementsWith (law : List Char → Value → Prop) (order : List (String × Value) → Prop) :
    List Char → List Value → Prop
  | last {cs : List Char} {v : Value} : ValWith law order cs v → ElementsWith law order cs [v]
  | cons {cs a b rest : List Char} {v : Value} {vs : List Value} : ValWith law order cs v → Ws a → Ws b →
      ElementsWith law order rest vs → ElementsWith law order (cs ++ a ++ ',' :: b ++ rest) (v :: vs)

inductive PairsWith (law : List Char → Value → Prop) (order : List (String × Value) → Prop) :
    List Char → List (String × Value) → Prop
  | last {k a b cs : List Char} {key : String} {v : Value} : Str k key → Ws a → Ws b → ValWith law order cs v →
      PairsWith law order (k ++ a ++ ':' :: b ++ cs) [(key, v)]
  | cons {k a b cs c d rest : List Char} {key : String} {v : Value} {ms : List (String × Value)} : Str k key →
      Ws a → Ws b → ValWith law order cs v → Ws c → Ws d → PairsWith law order rest ms →
      PairsWith law order (k ++ a ++ ':' :: b ++ cs ++ c ++ ',' :: d ++ rest) ((key, v) :: ms)

end

def StrictWith (law : List Char → Value → Prop) (order : List (String × Value) → Prop) (cs : List Char)
    (v : Value) : Prop :=
  ∃ a b c, cs = a ++ b ++ c ∧ Ws a ∧ ValWith law order b v ∧ Ws c

def Ascending (ms : List (String × Value)) : Prop := (ms.map (·.1)).Pairwise (· < ·)

def CanonicalNumber (cs : List Char) : Value → Prop
  | .integer n => ∀ cs' : List Char, Number cs' (.integer n) → cs.length ≤ cs'.length
  | .decimal d => d.Canonical cs
  | _ => False

end Rfc8259

structure Value.Canonical (v : Value) (s : String) : Prop where
  text : Rfc8259.StrictWith Rfc8259.CanonicalNumber Rfc8259.Ascending s.toList v
  printable : ∀ c ∈ s.toList, mustEscape c = false
  shortest : ∀ {s' : String}, Rfc8259.Text s'.toList v → (∀ c ∈ s'.toList, mustEscape c = false) →
    s.utf8ByteSize ≤ s'.utf8ByteSize
  lower : ∀ {s' : String}, Rfc8259.Text s'.toList v → (∀ c ∈ s'.toList, mustEscape c = false) →
    s'.utf8ByteSize ≤ s.utf8ByteSize → s.toList.countP Char.isUpper ≤ s'.toList.countP Char.isUpper

end ExactJSON

end

public section

namespace ExactJSON

open Rfc8259

variable {number : Decimal → String} {size : Char → Nat} {law : List Char → Value → Prop}
  {order : List (String × Value) → Prop}

mutual

private theorem valWith_val : ∀ {cs : List Char} {v : Value}, ValWith law order cs v → Val cs v
  | _, _, .null => .null
  | _, _, .true => .true
  | _, _, .false => .false
  | _, _, .number h _ => .number h
  | _, _, .string h => .string h
  | _, _, .emptyArray hw => .emptyArray hw
  | _, _, .array ha he hb => .array ha (elementsWith_elements he) hb
  | _, _, .emptyTable hw => .emptyTable hw
  | _, _, .table ha hm hb hperm _ => .table ha (pairsWith_pairs hm) hb hperm

private theorem elementsWith_elements : ∀ {cs : List Char} {vs : List Value}, ElementsWith law order cs vs →
    Elements cs vs
  | _, _, .last h => .last (valWith_val h)
  | _, _, .cons hv ha hb hr => .cons (valWith_val hv) ha hb (elementsWith_elements hr)

private theorem pairsWith_pairs : ∀ {cs : List Char} {ms : List (String × Value)}, PairsWith law order cs ms →
    Pairs cs ms
  | _, _, .last hk ha hb hv => .last hk ha hb (valWith_val hv)
  | _, _, .cons hk ha hb hv hc hd hr => .cons hk ha hb (valWith_val hv) hc hd (pairsWith_pairs hr)

end

mutual

private theorem val_valWith : ∀ {cs : List Char} {v : Value}, Val cs v →
    ValWith (fun _ _ => True) (fun _ => True) cs v
  | _, _, .null => .null
  | _, _, .true => .true
  | _, _, .false => .false
  | _, _, .number h => .number h trivial
  | _, _, .string h => .string h
  | _, _, .emptyArray hw => .emptyArray hw
  | _, _, .array ha he hb => .array ha (elements_elementsWith he) hb
  | _, _, .emptyTable hw => .emptyTable hw
  | _, _, .table ha hm hb hperm => .table ha (pairs_pairsWith hm) hb hperm trivial

private theorem elements_elementsWith : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    ElementsWith (fun _ _ => True) (fun _ => True) cs vs
  | _, _, .last h => .last (val_valWith h)
  | _, _, .cons hv ha hb hr => .cons (val_valWith hv) ha hb (elements_elementsWith hr)

private theorem pairs_pairsWith : ∀ {cs : List Char} {ms : List (String × Value)}, Pairs cs ms →
    PairsWith (fun _ _ => True) (fun _ => True) cs ms
  | _, _, .last hk ha hb hv => .last hk ha hb (val_valWith hv)
  | _, _, .cons hk ha hb hv hc hd hr => .cons hk ha hb (val_valWith hv) hc hd (pairs_pairsWith hr)

end

theorem Rfc8259.StrictWith.text {law : List Char → Value → Prop} {order : List (String × Value) → Prop}
    {cs : List Char} {v : Value} (h : Rfc8259.StrictWith law order cs v) : Rfc8259.Text cs v := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  exact text_iff_strict.mpr ⟨a, b, c, rfl, ha, valWith_val hb, hc⟩

theorem Rfc8259.text_iff_strictWith {cs : List Char} {v : Value} :
    Rfc8259.Text cs v ↔ Rfc8259.StrictWith (fun _ _ => True) (fun _ => True) cs v := by
  rw [text_iff_strict]
  constructor
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact ⟨a, b, c, rfl, ha, val_valWith hb, hc⟩
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    exact ⟨a, b, c, rfl, ha, valWith_val hb, hc⟩

private theorem ws_nil : Ws [] := fun _ h => nomatch h

private theorem ws_ascii {w : List Char} (h : Ws w) : ∀ c ∈ w, c.toNat < 0x80 := fun c hc => by
  rcases h c hc with rfl | rfl | rfl | rfl <;> decide

private theorem ws_empty (m : Measure number size) {w : List Char} (h : Ws w) (hc : cost size w = 0) : w = [] := by
  rw [cost_ascii m (ws_ascii h)] at hc
  exact List.eq_nil_of_length_eq_zero hc

private theorem toNat_ofNat {u : Nat} (h : u.isValidChar) : (Char.ofNat u).toNat = u := by
  unfold Char.ofNat
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

private theorem hexChar_mark : ∀ n, n < 16 → mark (hexChar n) = 0 := by decide

private theorem mark_zero {c : Char} (h : mark c = 0) : c.isUpper = false := by
  cases hu : c.isUpper with
  | false => rfl
  | true => simp [mark, hu] at h

private theorem hex_table : ∀ n, n < 128 →
    (hexValue? (Char.ofNat n)).all (fun k => (Char.ofNat n).isUpper || (decide (k < 16) && Char.ofNat n == hexChar k)) =
      true := by
  decide

private theorem hexValue_lower {x : Char} {k : Nat} (h : hexValue? x = some k) (hx : x.isUpper = false) :
    k < 16 ∧ x = hexChar k := by
  have ht := hex_table x.toNat (hexValue_ascii h)
  rw [Char.ofNat_toNat, h] at ht
  simpa [hx] using ht

private theorem hex4_values {a b c d : Char} {u : Nat} (h : hex4? a b c d = some u) :
    ∃ ka kb kc kd, hexValue? a = some ka ∧ hexValue? b = some kb ∧ hexValue? c = some kc ∧
      hexValue? d = some kd ∧ u = ka * 4096 + kb * 256 + kc * 16 + kd := by
  unfold hex4? at h
  cases ha : hexValue? a with
  | none => simp [ha] at h
  | some ka =>
    cases hb : hexValue? b with
    | none => simp [ha, hb] at h
    | some kb =>
      cases hc : hexValue? c with
      | none => simp [ha, hb, hc] at h
      | some kc =>
        cases hd : hexValue? d with
        | none => simp [ha, hb, hc, hd] at h
        | some kd =>
          simp [ha, hb, hc, hd] at h
          exact ⟨ka, kb, kc, kd, rfl, rfl, rfl, rfl, h.symm⟩

private theorem escapeChar_shape (c : Char) :
    (escapeChar c).toList = [c] ∨
      ((∀ x ∈ (escapeChar c).toList, x.toNat < 0x80) ∧ (escapeChar c).toList.length ≤ 2) ∨
      (escapeChar c).toList = ['\\', 'u', hexChar (c.toNat / 4096 % 16), hexChar (c.toNat / 256 % 16),
        hexChar (c.toNat / 16 % 16), hexChar (c.toNat % 16)] := by
  unfold escapeChar
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · exact .inr (.inl (by decide))
  split
  · refine .inr (.inr ?_)
    simp only [String.toList_append, Char.toString, String.toList_singleton, show "\\u".toList = ['\\', 'u'] from rfl,
      List.cons_append, List.nil_append]
  · exact .inl (by simp only [Char.toString, String.toList_singleton])

private theorem escape_shape {e c : Char} (h : unescape? e = some c) :
    (escapeChar c).toList = ['\\', e] ∨ ((escapeChar c).toList = [c] ∧ c.toNat < 0x80) := by
  unfold unescape? at h
  split at h <;> first
    | (cases h; exact .inl (by decide))
    | (cases h; exact .inr ⟨escapeChar_raw (by decide) (by decide) (by decide) (by decide), by decide⟩)
    | cases h

private theorem chars_unique (m : Measure number size) (hs : ∀ c : Char, size c < 6) :
    ∀ {t held : List Char}, Chars t held → (∀ c ∈ t, mustEscape c = false) →
      cost size t ≤ cost size (escapeList held) → cost mark t ≤ cost mark (escapeList held) → t = escapeList held
  | _, _, .nil, _, _, _ => escapeList_nil.symm
  | _, _, .plain (c := c) h1 h2 h3 ht, hp, hle, hup => by
    have hr := escapeChar_raw h1 h2 h3 (hp c (by simp))
    rw [escapeList_cons, cost_append, hr] at hle hup
    simp only [cost_cons, cost_nil] at hle hup
    have ih := chars_unique m hs ht (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [escapeList_cons, hr, ih, List.cons_append, List.nil_append]
  | _, _, .escape (e := e) (c := c) he ht, hp, hle, hup => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    rw [escapeList_cons, cost_append] at hle hup
    simp only [cost_cons] at hle hup
    rw [m.ascii '\\' (by decide), m.ascii e (unescape_ascii he)] at hle
    rcases escape_shape he with h | ⟨h, hlt⟩
    · rw [h] at hle hup
      simp only [cost_cons, cost_nil] at hle hup
      rw [m.ascii '\\' (by decide), m.ascii e (unescape_ascii he)] at hle
      have hm := chars_upper m ht (fun x hx => hp x (by simp [hx])) (by omega)
      have ih := chars_unique m hs ht (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
      rw [escapeList_cons, h, ih, List.cons_append, List.cons_append, List.nil_append]
    · rw [h, cost_cons, cost_nil, m.ascii c hlt] at hle
      omega
  | _, _, .unicode (a := a) (b := b) (c := c) (d := d) (u := u) hx hr ht, hp, hle, hup => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc', hd⟩ := hex4_ascii hx
    obtain ⟨ka, kb, kc, kd, va, vb, vc, vd, hu⟩ := hex4_values hx
    rw [escapeList_cons, cost_append] at hle hup
    simp only [cost_cons] at hle hup
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc',
      m.ascii _ hd] at hle
    rcases escapeChar_shape (Char.ofNat u) with h | ⟨h1, h2⟩ | h
    · rw [h, cost_cons, cost_nil] at hle
      have := hs (Char.ofNat u)
      omega
    · have := cost_literal m ⟨h1, h2⟩
      omega
    · rw [h] at hle hup
      simp only [cost_cons, cost_nil] at hle hup
      rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide),
        m.ascii _ (hexChar_ascii _ (Nat.mod_lt _ (by decide))), m.ascii _ (hexChar_ascii _ (Nat.mod_lt _ (by decide))),
        m.ascii _ (hexChar_ascii _ (Nat.mod_lt _ (by decide))),
        m.ascii _ (hexChar_ascii _ (Nat.mod_lt _ (by decide)))] at hle
      rw [hexChar_mark _ (Nat.mod_lt _ (by decide)), hexChar_mark _ (Nat.mod_lt _ (by decide)),
        hexChar_mark _ (Nat.mod_lt _ (by decide)), hexChar_mark _ (Nat.mod_lt _ (by decide))] at hup
      have hm := chars_upper m ht (fun x hx => hp x (by simp [hx])) (by omega)
      have ih := chars_unique m hs ht (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
      obtain ⟨la, ea⟩ := hexValue_lower va (mark_zero (by omega))
      obtain ⟨lb, eb⟩ := hexValue_lower vb (mark_zero (by omega))
      obtain ⟨lc, ec⟩ := hexValue_lower vc (mark_zero (by omega))
      obtain ⟨ld, ed⟩ := hexValue_lower vd (mark_zero (by omega))
      have hv : u.isValidChar := by
        rcases hr with hr | hr
        · exact .inl hr
        · exact .inr ⟨by omega, by omega⟩
      rw [escapeList_cons, h, toNat_ofNat hv, ih, ea, eb, ec, ed, show u / 4096 % 16 = ka by omega,
        show u / 256 % 16 = kb by omega, show u / 16 % 16 = kc by omega, show u % 16 = kd by omega]
      rfl
  | _, _, .surrogates (high := high) (low := low) hx _ _ hy _ _ ht, hp, hle, _ => by
    have hc := chars_cost m ht fun x hx => hp x (by simp [hx])
    obtain ⟨ha, hb, hc', hd⟩ := hex4_ascii hx
    obtain ⟨he, hf, hg, hh⟩ := hex4_ascii hy
    have hcost := escapeChar_cost m (Char.ofNat (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00)))
    rw [escapeList_cons, cost_append] at hle
    simp only [cost_cons] at hle
    rw [m.ascii '\\' (by decide), m.ascii 'u' (by decide), m.ascii _ ha, m.ascii _ hb, m.ascii _ hc', m.ascii _ hd,
      m.ascii _ he, m.ascii _ hf, m.ascii _ hg, m.ascii _ hh] at hle
    omega

private theorem str_unique (m : Measure number size) (hs : ∀ c : Char, size c < 6) {cs : List Char} {s : String}
    (h : Str cs s) (hp : ∀ c ∈ cs, mustEscape c = false)
    (hle : cost size cs ≤ cost size ('"' :: (escapeList s.toList ++ ['"'])))
    (hup : cost mark cs ≤ cost mark ('"' :: (escapeList s.toList ++ ['"']))) :
    cs = '"' :: (escapeList s.toList ++ ['"']) := by
  obtain ⟨t, held, rfl, hc, rfl⟩ := h
  rw [String.toList_ofList] at hle hup ⊢
  simp only [cost_cons, cost_append, cost_nil] at hle hup
  have := chars_unique m hs hc (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
  rw [this, List.cons_append]

private theorem itemsText_cons' (v : Value) {vs : List Value} (h : vs ≠ []) :
    Value.itemsText number (v :: vs) = (writeWith number v).toList ++ ',' :: Value.itemsText number vs := by
  obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  exact Value.itemsText_cons v w rest

private theorem membersText_cons' (k : String) (v : Value) {ms : List (String × Value)} (h : ms ≠ []) :
    Value.membersText number ((k, v) :: ms) =
      Value.memberText number k v ++ ',' :: Value.membersText number ms := by
  obtain ⟨q, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  exact Value.membersText_cons k v q rest

private theorem ascending_eq {t : Members none} {ms : List (String × Value)} (hperm : t.toList.Perm ms)
    (hord : Ascending ms) : ms = t.toList :=
  (List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1)
    (fun _ _ _ _ hab hba => absurd (Std.lt_trans hab hba) Std.lt_irrefl)
    (List.pairwise_map.mp (Members.toList_sorted t)) (List.pairwise_map.mp hord) hperm).symm

mutual

private theorem val_unique (m : Measure number size) (hs : ∀ c : Char, size c < 6)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false)
    (hlaw : ∀ (cs : List Char) (v : Value), Number cs v → law cs v → cs = (writeWith number v).toList) :
    ∀ {cs : List Char} {v : Value}, ValWith law Ascending cs v → (∀ c ∈ cs, mustEscape c = false) →
      cost size cs ≤ cost size (writeWith number v).toList →
      cost mark cs ≤ cost mark (writeWith number v).toList → cs = (writeWith number v).toList
  | _, _, .null, _, _, _ => Value.text_null.symm
  | _, _, .true, _, _, _ => (Value.text_boolean true).symm
  | _, _, .false, _, _, _ => (Value.text_boolean false).symm
  | _, _, .number h hl, _, _, _ => hlaw _ _ h hl
  | _, _, .string h, hp, hle, hup => by
    rw [Value.text_string] at hle hup ⊢
    exact str_unique m hs h hp hle hup
  | _, _, .emptyArray hw, _, hle, _ => by
    rw [Value.text_array, Value.itemsText_nil] at hle ⊢
    simp only [cost_cons, cost_append, cost_nil] at hle
    obtain rfl := ws_empty m hw (by omega)
    rfl
  | _, _, .array ha he hb, hp, hle, hup => by
    have hc := elements_cost m (elementsWith_elements he) fun x hx => hp x (by simp [hx])
    rw [Value.text_array] at hle hup ⊢
    simp only [cost_cons, cost_append, cost_nil] at hle hup
    have hm := elements_upper m hlower (elementsWith_elements he) (fun x hx => hp x (by simp [hx])) (by omega)
    have ih := elements_unique m hs hlower hlaw he (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [ws_empty m ha (by omega), ws_empty m hb (by omega), ih]
    simp only [List.cons_append, List.nil_append, List.append_nil]
  | _, _, .emptyTable hw, _, hle, _ => by
    rw [Value.text_table] at hle ⊢
    simp only [Members.toList, Value.membersText, cost_cons, cost_append, cost_nil] at hle
    obtain rfl := ws_empty m hw (by omega)
    rfl
  | _, _, .table ha hm hb hperm hord, hp, hle, hup => by
    have hms := ascending_eq hperm hord
    have hc := pairs_cost m (pairsWith_pairs hm) fun x hx => hp x (by simp [hx])
    rw [Value.text_table, ← hms] at hle hup ⊢
    simp only [cost_cons, cost_append, cost_nil] at hle hup
    have hu := pairs_upper m hlower (pairsWith_pairs hm) (fun x hx => hp x (by simp [hx])) (by omega)
    have ih := pairs_unique m hs hlower hlaw hm (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [ws_empty m ha (by omega), ws_empty m hb (by omega), ih]
    simp only [List.cons_append, List.nil_append, List.append_nil]

private theorem elements_unique (m : Measure number size) (hs : ∀ c : Char, size c < 6)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false)
    (hlaw : ∀ (cs : List Char) (v : Value), Number cs v → law cs v → cs = (writeWith number v).toList) :
    ∀ {cs : List Char} {vs : List Value}, ElementsWith law Ascending cs vs → (∀ c ∈ cs, mustEscape c = false) →
      cost size cs ≤ cost size (Value.itemsText number vs) →
      cost mark cs ≤ cost mark (Value.itemsText number vs) → cs = Value.itemsText number vs
  | _, _, .last h, hp, hle, hup => by
    rw [Value.itemsText_singleton] at hle hup ⊢
    exact val_unique m hs hlower hlaw h hp hle hup
  | _, _, .cons (v := v) hv ha hb hr, hp, hle, hup => by
    have hne := elements_ne_nil (elementsWith_elements hr)
    have c1 := val_cost m (valWith_val hv) fun x hx => hp x (by simp [hx])
    have c2 := elements_cost m (elementsWith_elements hr) fun x hx => hp x (by simp [hx])
    rw [itemsText_cons' v hne] at hle hup ⊢
    simp only [cost_cons, cost_append] at hle hup
    have u1 := val_upper m hlower (valWith_val hv) (fun x hx => hp x (by simp [hx])) (by omega)
    have u2 := elements_upper m hlower (elementsWith_elements hr) (fun x hx => hp x (by simp [hx])) (by omega)
    have i1 := val_unique m hs hlower hlaw hv (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    have i2 := elements_unique m hs hlower hlaw hr (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [ws_empty m ha (by omega), ws_empty m hb (by omega), i1, i2]
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem pairs_unique (m : Measure number size) (hs : ∀ c : Char, size c < 6)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false)
    (hlaw : ∀ (cs : List Char) (v : Value), Number cs v → law cs v → cs = (writeWith number v).toList) :
    ∀ {cs : List Char} {ms : List (String × Value)}, PairsWith law Ascending cs ms →
      (∀ c ∈ cs, mustEscape c = false) → cost size cs ≤ cost size (Value.membersText number ms) →
      cost mark cs ≤ cost mark (Value.membersText number ms) → cs = Value.membersText number ms
  | _, _, .last hk ha hb hv, hp, hle, hup => by
    have c1 := str_cost m hk fun x hx => hp x (by simp [hx])
    have c2 := val_cost m (valWith_val hv) fun x hx => hp x (by simp [hx])
    rw [Value.membersText_singleton] at hle hup ⊢
    simp only [Value.memberText, cost_cons, cost_append, cost_nil] at hle hup c1
    have u1 := str_upper m hk (fun x hx => hp x (by simp [hx])) (by
      simp only [cost_cons, cost_append, cost_nil]
      omega)
    have u2 := val_upper m hlower (valWith_val hv) (fun x hx => hp x (by simp [hx])) (by omega)
    simp only [cost_cons, cost_append, cost_nil] at u1
    have i1 := str_unique m hs hk (fun x hx => hp x (by simp [hx]))
      (by
        simp only [cost_cons, cost_append, cost_nil]
        omega)
      (by
        simp only [cost_cons, cost_append, cost_nil]
        omega)
    have i2 := val_unique m hs hlower hlaw hv (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [ws_empty m ha (by omega), ws_empty m hb (by omega), i1, i2]
    simp only [Value.memberText, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  | _, _, .cons (key := key) (v := v) hk ha hb hv hc hd hr, hp, hle, hup => by
    have hne := pairs_ne_nil (pairsWith_pairs hr)
    have c1 := str_cost m hk fun x hx => hp x (by simp [hx])
    have c2 := val_cost m (valWith_val hv) fun x hx => hp x (by simp [hx])
    have c3 := pairs_cost m (pairsWith_pairs hr) fun x hx => hp x (by simp [hx])
    rw [membersText_cons' key v hne] at hle hup ⊢
    simp only [Value.memberText, cost_cons, cost_append, cost_nil] at hle hup c1
    have u1 := str_upper m hk (fun x hx => hp x (by simp [hx])) (by
      simp only [cost_cons, cost_append, cost_nil]
      omega)
    have u2 := val_upper m hlower (valWith_val hv) (fun x hx => hp x (by simp [hx])) (by omega)
    have u3 := pairs_upper m hlower (pairsWith_pairs hr) (fun x hx => hp x (by simp [hx])) (by omega)
    simp only [cost_cons, cost_append, cost_nil] at u1
    have i1 := str_unique m hs hk (fun x hx => hp x (by simp [hx]))
      (by
        simp only [cost_cons, cost_append, cost_nil]
        omega)
      (by
        simp only [cost_cons, cost_append, cost_nil]
        omega)
    have i2 := val_unique m hs hlower hlaw hv (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    have i3 := pairs_unique m hs hlower hlaw hr (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
    rw [ws_empty m ha (by omega), ws_empty m hb (by omega), ws_empty m hc (by omega), ws_empty m hd (by omega), i1,
      i2, i3]
    simp only [Value.memberText, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

end

private theorem mustEscape_of_lt {c : Char} (h : c.toNat < 0x20) : mustEscape c = true := by
  simp [mustEscape, h]

private theorem chars_escapeChar (c : Char) {t held : List Char} (ht : Chars t held) :
    Chars ((escapeChar c).toList ++ t) (c :: held) := by
  unfold escapeChar
  split
  · rename_i h
    subst h
    rw [show ("\\\"" : String).toList = ['\\', '"'] from rfl]
    exact .escape (e := '"') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\\\" : String).toList = ['\\', '\\'] from rfl]
    exact .escape (e := '\\') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\b" : String).toList = ['\\', 'b'] from rfl]
    exact .escape (e := 'b') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\t" : String).toList = ['\\', 't'] from rfl]
    exact .escape (e := 't') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\n" : String).toList = ['\\', 'n'] from rfl]
    exact .escape (e := 'n') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\f" : String).toList = ['\\', 'f'] from rfl]
    exact .escape (e := 'f') rfl ht
  split
  · rename_i h
    subst h
    rw [show ("\\r" : String).toList = ['\\', 'r'] from rfl]
    exact .escape (e := 'r') rfl ht
  rename_i n1 n2 _ _ _ _ _
  split
  · rename_i hm
    have hc := mustEscape_lt hm
    simp only [String.toList_append, Char.toString, String.toList_singleton, show "\\u".toList = ['\\', 'u'] from rfl,
      List.cons_append, List.nil_append]
    have := Chars.unicode (hex4?_escape c (by omega)) (.inl (by omega)) ht
    rwa [Char.ofNat_toNat] at this
  · rename_i hm
    have lo : 0x20 ≤ c.toNat := Nat.le_of_not_lt fun hlt => hm (mustEscape_of_lt hlt)
    simp only [Char.toString, String.toList_singleton, List.singleton_append]
    exact .plain lo n1 n2 ht

private theorem chars_escapeList : ∀ cs : List Char, Chars (escapeList cs) cs
  | [] => by
    rw [escapeList_nil]
    exact .nil
  | c :: cs => by
    rw [escapeList_cons]
    exact chars_escapeChar c (chars_escapeList cs)

private theorem str_stringText (s : String) : Str ('"' :: (escapeList s.toList ++ ['"'])) s :=
  ⟨escapeList s.toList, s.toList, rfl, chars_escapeList s.toList, String.ofList_toList.symm⟩

mutual

private theorem val_write (hnum : Spells number) (hint : ∀ n : Int, law (toString n).toList (.integer n))
    (hdec : ∀ d : Decimal, law (number d).toList (.decimal d)) :
    (v : Value) → ValWith law Ascending (writeWith number v).toList v
  | .null => by
    rw [Value.text_null]
    exact .null
  | .boolean true => by
    rw [Value.text_boolean]
    exact .true
  | .boolean false => by
    rw [Value.text_boolean]
    exact .false
  | .integer n => by
    rw [Value.text_integer]
    exact .number (integer_number n) (hint n)
  | .decimal d => by
    rw [Value.text_decimal]
    exact .number (hnum d) (hdec d)
  | .string s => by
    rw [Value.text_string]
    exact .string (str_stringText s)
  | .array ⟨items⟩ => by
    rw [Value.text_array]
    rcases items_write hnum hint hdec items with h | h
    · subst h
      rw [Value.itemsText_nil]
      exact .emptyArray ws_nil
    · have := ValWith.array ws_nil h ws_nil
      simp only [List.cons_append, List.nil_append, List.append_nil] at this
      exact this
  | .table members => by
    rw [Value.text_table]
    rcases members_write hnum hint hdec members with h | h
    · have hm : members = .nil := by
        cases members with
        | nil => rfl
        | cons k hk v rest => cases h
      subst hm
      exact .emptyTable ws_nil
    · have := ValWith.table ws_nil h ws_nil (List.Perm.refl _) (Members.toList_sorted members)
      simp only [List.cons_append, List.nil_append, List.append_nil] at this
      exact this

private theorem items_write (hnum : Spells number) (hint : ∀ n : Int, law (toString n).toList (.integer n))
    (hdec : ∀ d : Decimal, law (number d).toList (.decimal d)) :
    (items : List Value) → items = [] ∨ ElementsWith law Ascending (Value.itemsText number items) items
  | [] => .inl rfl
  | [v] => .inr (by
      rw [Value.itemsText_singleton]
      exact .last (val_write hnum hint hdec v))
  | v :: w :: rest => by
    rcases items_write hnum hint hdec (w :: rest) with h | h
    · cases h
    · refine .inr ?_
      rw [Value.itemsText_cons]
      have := ElementsWith.cons (a := []) (b := []) (val_write hnum hint hdec v) ws_nil ws_nil h
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at this
      exact this

private theorem members_write (hnum : Spells number) (hint : ∀ n : Int, law (toString n).toList (.integer n))
    (hdec : ∀ d : Decimal, law (number d).toList (.decimal d)) {lo : Option String} :
    (members : Members lo) → members.toList = [] ∨
      PairsWith law Ascending (Value.membersText number members.toList) members.toList
  | .nil => .inl rfl
  | .cons k _ v .nil => .inr (by
      simp only [Members.toList, Value.membersText_singleton]
      have := PairsWith.last (a := []) (b := []) (str_stringText k) ws_nil ws_nil (val_write hnum hint hdec v)
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at this
      exact this)
  | .cons k _ v (.cons k' h' v' rest) => by
    rcases members_write hnum hint hdec (.cons k' h' v' rest) with h | h
    · cases h
    · refine .inr ?_
      simp only [Members.toList] at h ⊢
      rw [Value.membersText_cons]
      have := PairsWith.cons (a := []) (b := []) (c := []) (d := []) (str_stringText k) ws_nil ws_nil
        (val_write hnum hint hdec v) ws_nil ws_nil h
      simp only [Value.memberText, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      exact this

end

theorem writeWith_strictWith (hnum : Spells number) {law : List Char → Value → Prop}
    (hint : ∀ n : Int, law (toString n).toList (.integer n)) (hdec : ∀ d : Decimal, law (number d).toList (.decimal d))
    (v : Value) : Rfc8259.StrictWith law Rfc8259.Ascending (writeWith number v).toList v :=
  ⟨[], (writeWith number v).toList, [], (List.append_nil _).symm, ws_nil, val_write hnum hint hdec v, ws_nil⟩

theorem writeWith_unique (hnum : Spells number)
    (hshort : ∀ (d : Decimal) (cs : List Char), Rfc8259.Number cs (.decimal d) → (number d).length ≤ cs.length)
    (hlower : ∀ d : Decimal, ∀ c ∈ (number d).toList, c.isUpper = false)
    (hascii : ∀ c : Char, c.toNat < 0x80 → size c = 1) (hmax : ∀ c : Char, size c < 6)
    {law : List Char → Value → Prop}
    (hlaw : ∀ (cs : List Char) (v : Value), Rfc8259.Number cs v → law cs v → cs = (writeWith number v).toList)
    {cs : List Char} {v : Value} (h : Rfc8259.StrictWith law Rfc8259.Ascending cs v)
    (hp : ∀ c ∈ cs, mustEscape c = false)
    (hle : (cs.map size).sum ≤ ((writeWith number v).toList.map size).sum)
    (hup : cs.countP Char.isUpper ≤ (writeWith number v).toList.countP Char.isUpper) :
    cs = (writeWith number v).toList := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  have m : Measure number size := ⟨hascii, fun c => Nat.le_of_lt (hmax c), hnum, hshort⟩
  have hle' : cost size (a ++ b ++ c) ≤ cost size (writeWith number v).toList := hle
  rw [← cost_mark, ← cost_mark] at hup
  rw [cost_append, cost_append] at hle' hup
  have hcost := val_cost m (valWith_val hb) fun x hx => hp x (by simp [hx])
  have hmark := val_upper m hlower (valWith_val hb) (fun x hx => hp x (by simp [hx])) (by omega)
  obtain rfl := ws_empty m ha (by omega)
  obtain rfl := ws_empty m hc (by omega)
  have := val_unique m hmax hlower hlaw hb (fun x hx => hp x (by simp [hx])) (by omega) (by omega)
  rw [List.nil_append, List.append_nil]
  exact this

theorem Value.write_canonical (v : Value) : v.Canonical (write v) where
  text := writeWith_strictWith Decimal.text_spells
    (fun n cs' h => by
      rw [String.length_toList]
      exact integer_shortest h)
    Decimal.text_canonical v
  printable := write_no_control v
  shortest := write_shortest
  lower := write_upper

private theorem canonicalNumber_eq (cs : List Char) (v : Value) (h : Number cs v) (hc : CanonicalNumber cs v) :
    cs = (write v).toList := by
  cases v with
  | integer n =>
    rw [Value.text_integer]
    refine integer_unique h ?_
    have := hc (toString n).toList (integer_number n)
    rwa [String.length_toList] at this
  | decimal d =>
    rw [Value.text_decimal]
    exact Decimal.Canonical.eq_text hc
  | _ => exact hc.elim

theorem Value.Canonical.eq_write {v : Value} {s : String} (h : v.Canonical s) : s = write v := by
  have ht := (Value.write_canonical v).text.text
  have hp := write_no_control v
  have hle := h.shortest ht hp
  have hup := h.lower ht hp (write_shortest h.text.text h.printable)
  rw [utf8ByteSize_eq, utf8ByteSize_eq] at hle
  exact String.toList_inj.mp (writeWith_unique Decimal.text_spells (fun _ _ => Decimal.text_shortest) text_lower
    utf8Size_ascii (fun c => Nat.lt_of_le_of_lt c.utf8Size_le_four (by decide)) canonicalNumber_eq h.text h.printable
    hle hup)

theorem Value.canonical_iff {v : Value} {s : String} : v.Canonical s ↔ s = write v :=
  ⟨Value.Canonical.eq_write, fun h => h ▸ Value.write_canonical v⟩

end ExactJSON
