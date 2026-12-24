module

public import ExactJSON.Text
public import ExactJSON.DecimalText

public section

namespace ExactJSON

abbrev CleanChar (c : Char) : Prop :=
  0x20 ≤ c.toNat ∧ ¬(0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∧ c.toNat ≠ 0x2028 ∧ c.toNat ≠ 0x2029

abbrev Printable (cs : List Char) : Prop := ∀ c ∈ cs, CleanChar c

private theorem cleanChar_of_mustEscape {c : Char} (h : mustEscape c = false) : CleanChar c := by
  simp only [mustEscape, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨by omega, ?_, h3, h4⟩
  rintro ⟨a, b⟩
  rcases h2 with h2 | h2 <;> omega

private theorem mustEscape_eq_false {c : Char} (h : CleanChar c) : mustEscape c = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [mustEscape, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq]
  omega

private theorem printable_append {a b : List Char} (ha : Printable a) (hb : Printable b) : Printable (a ++ b) :=
  List.forall_mem_append.mpr ⟨ha, hb⟩

private theorem printable_string_append {s t : String} (hs : Printable s.toList) (ht : Printable t.toList) :
    Printable (s ++ t).toList := by
  rw [String.toList_append]
  exact printable_append hs ht

private theorem printable_of_isDigit {c : Char} (h : c.isDigit = true) : CleanChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have low := UInt32.le_iff_toNat_le.mp h.1
  have high := UInt32.le_iff_toNat_le.mp h.2
  have l : 0x30 ≤ c.toNat := Nat.le_trans (by decide) low
  have u : c.toNat ≤ 0x39 := Nat.le_trans high (by decide)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem printable_toDigits (n : Nat) : Printable (Nat.toDigits 10 n) := fun _ h =>
  printable_of_isDigit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)

private theorem printable_natRepr (n : Nat) : Printable n.repr.toList := by
  rw [Nat.toList_repr]
  exact printable_toDigits n

private theorem printable_intToString (n : Int) : Printable (toString n).toList := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · exact printable_natRepr _
  · exact printable_string_append (by decide) (printable_natRepr _)

private theorem printable_hexChar : ∀ n, n < 16 → CleanChar (hexChar n) := by decide

private theorem printable_escapeChar (c : Char) : Printable (escapeChar c).toList := by
  unfold escapeChar
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · simp only [String.toList_append, Char.toString, String.toList_singleton]
    refine printable_append (printable_append (printable_append (printable_append (by decide) ?_) ?_) ?_) ?_ <;>
      exact List.forall_mem_singleton.mpr (printable_hexChar _ (Nat.mod_lt _ (by decide)))
  · rename_i raw
    simp only [Char.toString, String.toList_singleton]
    exact List.forall_mem_singleton.mpr (cleanChar_of_mustEscape (by simpa using raw))

private theorem printable_stringText (s : String) : Printable (stringText s).toList := by
  rw [stringText_toList]
  refine List.forall_mem_cons.mpr ⟨by decide, printable_append ?_ (by decide)⟩
  intro c hc
  obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
  exact printable_escapeChar d c hd

private theorem hexChar_lower : ∀ n, n < 16 → (hexChar n).isUpper = false := by decide

theorem escapeChar_upper {c x : Char} (h : x ∈ (escapeChar c).toList) (hx : x.isUpper = true) : x = c := by
  have lower : ∀ {l : List Char}, (∀ y ∈ l, y.isUpper = false) → x ∈ l → x = c := fun hl hm =>
    absurd hx (by simp [hl x hm])
  unfold escapeChar at h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · exact lower (by decide) h
  split at h
  · refine lower ?_ h
    simp only [String.toList_append, Char.toString, String.toList_singleton]
    refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨by decide, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact List.forall_mem_singleton.mpr (hexChar_lower _ (Nat.mod_lt _ (by decide)))
  · simpa only [Char.toString, String.toList_singleton, List.mem_singleton] using h

theorem stringText_upper {s : String} {x : Char} (h : x ∈ (stringText s).toList) (hx : x.isUpper = true) :
    x ∈ s.toList := by
  rw [stringText_toList, List.mem_cons, List.mem_append, List.mem_singleton] at h
  rcases h with rfl | h | rfl
  · exact absurd hx (by decide)
  · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp h
    exact escapeChar_upper hxc hx ▸ hc
  · exact absurd hx (by decide)

private theorem cleanChar_of_numberChar {c : Char} (h : Rfc8259.isNumberChar c = true) : CleanChar c := by
  simp only [Rfc8259.isNumberChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | rfl) | rfl) | rfl) | rfl) | rfl
  · exact printable_of_isDigit h
  all_goals decide

variable {number : Decimal → String}

private theorem printable_number (hnum : Spells number) (d : Decimal) : Printable (number d).toList := fun c hc =>
  cleanChar_of_numberChar (Rfc8259.number_chars (hnum d) c hc)

mutual

private theorem printable_write (hnum : Spells number) : (v : Value) → Printable (writeWith number v).toList
  | .null => by
    simp only [writeWith]
    decide
  | .boolean b => by cases b <;> simp only [writeWith] <;> decide
  | .integer n => by
    simp only [writeWith]
    exact printable_intToString n
  | .decimal d => by
    simp only [writeWith]
    exact printable_number hnum d
  | .string s => by
    simp only [writeWith]
    exact printable_stringText s
  | .array ⟨items⟩ => by
    simp only [writeWith]
    exact printable_string_append (printable_string_append (by decide) (printable_writeItems hnum items)) (by decide)
  | .table members => by
    simp only [writeWith]
    exact printable_string_append (printable_string_append (by decide) (printable_writeMembers hnum members))
      (by decide)

private theorem printable_writeItems (hnum : Spells number) : (items : List Value) →
    Printable (writeItemsWith number items).toList
  | [] => by
    simp only [writeItemsWith]
    decide
  | [v] => by
    simp only [writeItemsWith]
    exact printable_write hnum v
  | v :: w :: rest => by
    simp only [writeItemsWith]
    exact printable_string_append (printable_string_append (printable_write hnum v) (by decide))
      (printable_writeItems hnum (w :: rest))

private theorem printable_writeMembers (hnum : Spells number) {lo : Option String} : (members : Members lo) →
    Printable (writeMembersWith number members).toList
  | .nil => by
    simp only [writeMembersWith]
    decide
  | .cons k _ v .nil => by
    simp only [writeMembersWith]
    exact printable_string_append (printable_string_append (printable_stringText k) (by decide))
      (printable_write hnum v)
  | .cons k _ v (.cons k' h' v' rest) => by
    simp only [writeMembersWith]
    exact printable_string_append (printable_string_append (printable_string_append
      (printable_string_append (printable_stringText k) (by decide)) (printable_write hnum v)) (by decide))
      (printable_writeMembers hnum (.cons k' h' v' rest))

end

theorem writeWith_printable (hnum : Spells number) (v : Value) : Printable (writeWith number v).toList :=
  printable_write hnum v

theorem writeWith_no_control (hnum : Spells number) (v : Value) :
    ∀ c ∈ (writeWith number v).toList, mustEscape c = false :=
  fun c hc => mustEscape_eq_false (printable_write hnum v c hc)

theorem write_no_control (v : Value) : ∀ c ∈ (write v).toList, mustEscape c = false :=
  writeWith_no_control Decimal.text_spells v

end ExactJSON
