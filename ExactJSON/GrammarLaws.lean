module

public import ExactJSON.Grammar
public import ExactJSON.ValueLaws

public section

namespace ExactJSON

namespace Rfc8259

private theorem char_range (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have hv : c.toNat.isValidChar := c.valid
  simpa [Nat.isValidChar] using hv

private theorem decode_cons {u : Nat} (rest : List Nat) (hu : ¬(0xD800 ≤ u ∧ u < 0xE000)) :
    decodeUtf16 (u :: rest) = (Char.ofNat u :: ·) <$> decodeUtf16 rest := by
  rw [decodeUtf16.eq_def]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem decode_pair {u l : Nat} (rest : List Nat) (hu : 0xD800 ≤ u ∧ u < 0xDC00)
    (hl : 0xDC00 ≤ l ∧ l < 0xE000) :
    decodeUtf16 (u :: l :: rest) =
      (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)) :: ·) <$> decodeUtf16 rest := by
  simp only [decodeUtf16]
  rw [ite_eq_left hu, ite_eq_left hl]

private theorem decode_surrogate_end {u : Nat} (hu : 0xD800 ≤ u ∧ u < 0xE000) : decodeUtf16 [u] = none := by
  simp only [decodeUtf16]
  by_cases h : 0xD800 ≤ u ∧ u < 0xDC00
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

private theorem decode_low {u : Nat} (rest : List Nat) (hu : 0xDC00 ≤ u ∧ u < 0xE000) : decodeUtf16 (u :: rest) = none := by
  rw [decodeUtf16.eq_def]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hu]

private theorem decode_unpaired {u l : Nat} (rest : List Nat) (hu : 0xD800 ≤ u ∧ u < 0xDC00)
    (hl : ¬(0xDC00 ≤ l ∧ l < 0xE000)) : decodeUtf16 (u :: l :: rest) = none := by
  simp only [decodeUtf16]
  rw [ite_eq_left hu, ite_eq_right hl]

private theorem decode_utf16 (c : Char) (rest : List Nat) :
    decodeUtf16 (utf16 c ++ rest) = (c :: ·) <$> decodeUtf16 rest := by
  have hr := char_range c
  unfold utf16
  by_cases hb : c.toNat < 0x10000
  · rw [ite_eq_left hb, List.singleton_append, decode_cons _ (by omega), Char.ofNat_toNat]
  · rw [ite_eq_right hb, List.cons_append, List.cons_append, List.nil_append, decode_pair _ (by omega) (by omega)]
    have hx : 0x10000 + (0xD800 + (c.toNat - 0x10000) / 0x400 - 0xD800) * 0x400 +
        (0xDC00 + (c.toNat - 0x10000) % 0x400 - 0xDC00) = c.toNat := by omega
    rw [hx, Char.ofNat_toNat]

private theorem utf16_head (c : Char) (rest : List Nat) :
    ∃ x tail, utf16 c ++ rest = x :: tail ∧ ¬(0xDC00 ≤ x ∧ x < 0xE000) := by
  have hr := char_range c
  unfold utf16
  by_cases hb : c.toNat < 0x10000
  · rw [ite_eq_left hb]
    exact ⟨_, _, rfl, by omega⟩
  · rw [ite_eq_right hb]
    exact ⟨_, _, rfl, by omega⟩

private theorem unescape_small {e c : Char} (h : unescape? e = some c) : c.toNat < 0x80 := by
  unfold unescape? at h
  split at h <;> first | (cases h; decide) | cases h

private theorem map_cons_eq_some {c : Char} {x : Option (List Char)} {held : List Char}
    (h : (c :: ·) <$> x = some held) : ∃ rest, x = some rest ∧ held = c :: rest := by
  cases x with
  | none => cases h
  | some l =>
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    exact ⟨l, rfl, h.symm⟩

/-- The characters of a string's text, by ExactJSON's grammar, are UTF-16 units by RFC 8259's, which decode to them. -/
theorem units_of_chars : ∀ {t held : List Char}, Chars t held → ∃ us, Units t us ∧ decodeUtf16 us = some held
  | _, _, .nil => ⟨[], .nil, by simp [decodeUtf16]⟩
  | _, _, .plain h1 h2 h3 rest => by
    obtain ⟨us, hu, hd⟩ := units_of_chars rest
    exact ⟨_, .plain h1 h2 h3 hu, by rw [decode_utf16, hd]; rfl⟩
  | _, _, .escape he rest => by
    obtain ⟨us, hu, hd⟩ := units_of_chars rest
    have hs := unescape_small he
    exact ⟨_, .escape he hu, by rw [decode_cons _ (by omega), hd, Char.ofNat_toNat]; rfl⟩
  | _, _, .unicode hx hr rest => by
    obtain ⟨us, hu, hd⟩ := units_of_chars rest
    exact ⟨_, .unicode hx hu, by rw [decode_cons _ (by omega), hd]; rfl⟩
  | _, _, .surrogates hx h1 h2 hy h3 h4 rest => by
    obtain ⟨us, hu, hd⟩ := units_of_chars rest
    exact ⟨_, .unicode hx (.unicode hy hu), by rw [decode_pair _ ⟨h1, h2⟩ ⟨h3, h4⟩, hd]; rfl⟩

private theorem chars_of_units_le : ∀ (n : Nat) {t : List Char} {us : List Nat} {held : List Char}, t.length ≤ n →
    Units t us → decodeUtf16 us = some held → Chars t held := by
  intro n
  induction n with
  | zero =>
    intro t us held hlen hu hd
    cases hu with
    | nil =>
      simp only [decodeUtf16, Option.some.injEq] at hd
      subst hd
      exact .nil
    | plain => simp at hlen
    | escape => simp at hlen
    | unicode => simp at hlen
  | succ n ih =>
    intro t us held hlen hu hd
    cases hu with
    | nil =>
      simp only [decodeUtf16, Option.some.injEq] at hd
      subst hd
      exact .nil
    | @plain c t' us' h1 h2 h3 rest =>
      rw [decode_utf16] at hd
      obtain ⟨held', hd', rfl⟩ := map_cons_eq_some hd
      exact .plain h1 h2 h3 (ih (by simp at hlen; omega) rest hd')
    | @escape e c t' us' he rest =>
      have hs := unescape_small he
      rw [decode_cons _ (by omega), Char.ofNat_toNat] at hd
      obtain ⟨held', hd', rfl⟩ := map_cons_eq_some hd
      exact .escape he (ih (by simp at hlen; omega) rest hd')
    | @unicode a b c d u t' us' hx rest =>
      by_cases hsur : 0xD800 ≤ u ∧ u < 0xE000
      · by_cases hhigh : u < 0xDC00
        · cases rest with
          | nil => rw [decode_surrogate_end hsur] at hd; cases hd
          | @plain c' t'' us'' _ _ _ _ =>
            obtain ⟨x, tail, he, hx'⟩ := utf16_head c' us''
            rw [he, decode_unpaired _ ⟨hsur.1, hhigh⟩ hx'] at hd
            cases hd
          | @escape e c' t'' us'' he _ =>
            have hs := unescape_small he
            rw [decode_unpaired _ ⟨hsur.1, hhigh⟩ (by omega)] at hd
            cases hd
          | @unicode e f g h l t'' us'' hy rest' =>
            by_cases hlow : 0xDC00 ≤ l ∧ l < 0xE000
            · rw [decode_pair _ ⟨hsur.1, hhigh⟩ hlow] at hd
              obtain ⟨held', hd', rfl⟩ := map_cons_eq_some hd
              exact .surrogates hx hsur.1 hhigh hy hlow.1 hlow.2 (ih (by simp at hlen; omega) rest' hd')
            · rw [decode_unpaired _ ⟨hsur.1, hhigh⟩ hlow] at hd
              cases hd
        · rw [decode_low _ ⟨by omega, hsur.2⟩] at hd
          cases hd
      · rw [decode_cons _ hsur] at hd
        obtain ⟨held', hd', rfl⟩ := map_cons_eq_some hd
        exact .unicode hx (by omega) (ih (by simp at hlen; omega) rest hd')

/-- UTF-16 units of a string's text by RFC 8259's grammar that decode are its characters by ExactJSON's. -/
theorem chars_of_units {t : List Char} {us : List Nat} {held : List Char} (hu : Units t us)
    (hd : decodeUtf16 us = some held) : Chars t held :=
  chars_of_units_le t.length (Nat.le_refl _) hu hd

/-- A string by ExactJSON's grammar is one by RFC 8259's, whose units decode to it. -/
theorem quoted_of_str {cs : List Char} {s : String} (h : Str cs s) :
    ∃ us held, Quoted cs us ∧ decodeUtf16 us = some held ∧ s = String.ofList held := by
  obtain ⟨t, held, hcs, hc, hs⟩ := h
  obtain ⟨us, hu, hd⟩ := units_of_chars hc
  exact ⟨us, held, ⟨t, hcs, hu⟩, hd, hs⟩

private theorem str_of_quoted {cs : List Char} {us : List Nat} {held : List Char} (h : Quoted cs us)
    (hd : decodeUtf16 us = some held) : Str cs (String.ofList held) := by
  obtain ⟨t, hcs, hu⟩ := h
  exact ⟨t, held, hcs, chars_of_units hu hd, rfl⟩

mutual

private theorem node_of_val : ∀ {cs : List Char} {v : Value}, Val cs v → ∃ t, Node cs t ∧ Faithful t v
  | _, _, .null => ⟨_, .null, .null⟩
  | _, _, .true => ⟨_, .true, .boolean true⟩
  | _, _, .false => ⟨_, .false, .boolean false⟩
  | _, _, .number h => ⟨_, .number h, .number _⟩
  | _, _, .string h => by
    obtain ⟨us, held, hq, hd, rfl⟩ := quoted_of_str h
    exact ⟨_, .string hq, .string hd⟩
  | _, _, .emptyArray h => ⟨_, .emptyArray h, .array .nil⟩
  | _, _, .array ha he hb => by
    obtain ⟨xs, hi, hf⟩ := items_of_elements he
    exact ⟨_, .array ha hi hb, .array hf⟩
  | _, _, .emptyTable h => ⟨_, .emptyObject h, .object .nil List.Perm.nil⟩
  | _, _, .table ha hm hb hp => by
    obtain ⟨fs, hfs, hff⟩ := fields_of_pairs hm
    exact ⟨_, .object ha hfs hb, .object hff hp⟩

/-- An array's elements by ExactJSON's grammar are its items by RFC 8259's, whose trees hold them. -/
theorem items_of_elements : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    ∃ xs, Items cs xs ∧ FaithfulItems xs vs
  | _, _, .last h => by
    obtain ⟨x, hn, hf⟩ := node_of_val h
    exact ⟨_, .last hn, .cons hf .nil⟩
  | _, _, .cons hv ha hb hr => by
    obtain ⟨x, hn, hf⟩ := node_of_val hv
    obtain ⟨xs, hi, hfi⟩ := items_of_elements hr
    exact ⟨_, .cons hn ha hb hi, .cons hf hfi⟩

/-- A table's members by ExactJSON's grammar are its members by RFC 8259's, whose trees hold them. -/
theorem fields_of_pairs : ∀ {cs : List Char} {ms : List (String × Value)}, Pairs cs ms →
    ∃ fs, Fields cs fs ∧ FaithfulFields fs ms
  | _, _, .last hk ha hb hv => by
    obtain ⟨us, held, hq, hd, rfl⟩ := quoted_of_str hk
    obtain ⟨x, hn, hf⟩ := node_of_val hv
    exact ⟨_, .last hq ha hb hn, .cons hd hf .nil⟩
  | _, _, .cons hk ha hb hv hc hd hr => by
    obtain ⟨us, held, hq, hdec, rfl⟩ := quoted_of_str hk
    obtain ⟨x, hn, hf⟩ := node_of_val hv
    obtain ⟨fs, hfs, hff⟩ := fields_of_pairs hr
    exact ⟨_, .cons hq ha hb hn hc hd hfs, .cons hdec hf hff⟩

end

mutual

private theorem val_of_node : ∀ {cs : List Char} {t : Tree} {v : Value}, Node cs t → Faithful t v → Val cs v
  | _, _, _, .null, .null => .null
  | _, _, _, .true, .boolean _ => .true
  | _, _, _, .false, .boolean _ => .false
  | _, _, _, .number h, .number _ => .number h
  | _, _, _, .string hq, .string hd => .string (str_of_quoted hq hd)
  | _, _, _, .emptyArray h, .array .nil => .emptyArray h
  | _, _, _, .array ha hi hb, .array hf => .array ha (elements_of_items hi hf) hb
  | _, _, _, .emptyObject h, .object .nil hp => by
    obtain rfl : _ = Members.nil := Members.toList_inj hp.eq_nil
    exact .emptyTable h
  | _, _, _, .object ha hfs hb, .object hff hp => .table ha (pairs_of_fields hfs hff) hb hp

private theorem elements_of_items : ∀ {cs : List Char} {xs : List Tree} {vs : List Value}, Items cs xs →
    FaithfulItems xs vs → Elements cs vs
  | _, _, _, .last hn, .cons hf .nil => .last (val_of_node hn hf)
  | _, _, _, .cons hn ha hb hi, .cons hf hfi => .cons (val_of_node hn hf) ha hb (elements_of_items hi hfi)

private theorem pairs_of_fields : ∀ {cs : List Char} {fs : List (List Nat × Tree)} {ms : List (String × Value)},
    Fields cs fs → FaithfulFields fs ms → Pairs cs ms
  | _, _, _, .last hq ha hb hn, .cons hd hf .nil => .last (str_of_quoted hq hd) ha hb (val_of_node hn hf)
  | _, _, _, .cons hq ha hb hn hc hd' hr, .cons hd hf hff =>
    .cons (str_of_quoted hq hd) ha hb (val_of_node hn hf) hc hd' (pairs_of_fields hr hff)

end

theorem text_iff_strict {cs : List Char} {v : Value} : Text cs v ↔ Strict cs v := by
  constructor
  · rintro ⟨t, ⟨a, b, c, rfl, ha, hb, hc⟩, hf⟩
    exact ⟨a, b, c, rfl, ha, val_of_node hb hf, hc⟩
  · rintro ⟨a, b, c, rfl, ha, hb, hc⟩
    obtain ⟨t, hn, hf⟩ := node_of_val hb
    exact ⟨t, ⟨a, b, c, rfl, ha, hn, hc⟩, hf⟩

end Rfc8259

end ExactJSON
