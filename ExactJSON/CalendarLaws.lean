module

public import ExactJSON.Calendar

/-!
The laws of the grammar of dates and times of `ExactJSON.Calendar`. It reads the text of a date or time as that date
or time (`DateTime.read?_text`), so `DateTime.parse?`, the grammar kept to the canonical texts, parses each from its
text. A reader of another format that reads dates and times by the grammar needs the rest: what the grammar leaves of a
text is shorter than the text (`DateTime.read?_length`), and it reads nothing from a text that starts with a character
other than a digit (`DateTime.read?_none`), or with digits and then a character that is none of a digit, `-` and `:`
(`DateTime.read?_digits`).
-/

public section

namespace ExactJSON

/-! ### The text of a date or time is read as it -/

namespace Calendar

private theorem pad_toList (w n : Nat) :
    (pad w n).toList = List.replicate (w - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n := by
  simp [pad]

private theorem pad_length (w n : Nat) (hw : 0 < w) (h : n < 10 ^ w) : (pad w n).toList.length = w := by
  rw [pad_toList, List.length_append, List.length_replicate]
  have := (Nat.length_toDigits_le_iff (by decide) hw).mpr h
  omega

private theorem pad_isDigit (w n : Nat) : ∀ c ∈ (pad w n).toList, c.isDigit = true := by
  rw [pad_toList]
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]
    rfl
  · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

private theorem pad_value (w n : Nat) : Rfc8259.digitsValue (pad w n).toList = n := by
  rw [Rfc8259.digitsValue_eq, pad_toList, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero,
    Nat.ofDigitChars_ten_toDigits]

private theorem digits?_pad (w n : Nat) : digits? (pad w n).toList = some n := by
  simp [digits?, List.all_eq_true.mpr (pad_isDigit w n), pad_value]

/-- The two digits that `pad 2` writes for `n`, which `digits?` reads as `n`. -/
private theorem pad_two {n : Nat} (h : n < 10 ^ 2) : ∃ a b, (pad 2 n).toList = [a, b] ∧ digits? [a, b] = some n := by
  have e := List.eq_getElem_of_length_eq_two _ (pad_length 2 n (by decide) h)
  exact ⟨_, _, e, by rw [← e]; exact digits?_pad 2 n⟩

/-- The four digits that `pad 4` writes for `n`, which `digits?` reads as `n`. -/
private theorem pad_four {n : Nat} (h : n < 10 ^ 4) :
    ∃ a b c e, (pad 4 n).toList = [a, b, c, e] ∧ digits? [a, b, c, e] = some n := by
  have e := List.eq_getElem_of_length_eq_four _ (pad_length 4 n (by decide) h)
  exact ⟨_, _, _, _, e, by rw [← e]; exact digits?_pad 4 n⟩

private theorem trailing_zeros (l : List Char) :
    (l.reverse.dropWhile (· = '0')).reverse ++
      List.replicate (l.length - (l.reverse.dropWhile (· = '0')).reverse.length) '0' = l := by
  have h1 := List.takeWhile_append_dropWhile (p := fun c => decide (c = '0')) (l := l.reverse)
  have hT : l.reverse.takeWhile (fun c => decide (c = '0')) =
      List.replicate (l.reverse.takeWhile (fun c => decide (c = '0'))).length '0' := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.all_eq_true.mp List.all_takeWhile b hb
    simpa using this
  have hlen := congrArg List.length h1
  simp only [List.length_append, List.length_reverse] at hlen
  conv => rhs; rw [← List.reverse_reverse l, ← h1]
  rw [List.reverse_append, hT, List.reverse_replicate, List.length_reverse]
  congr 2
  omega

/-- The digits of the fraction of a second that `fraction` writes for `ns`, which is not 0: at least one, at most
nine, and read as `ns`. -/
private theorem fraction_digits {ns : Nat} (h0 : ns ≠ 0) (h1 : ns < 1000000000) :
    ∃ c cs, (fraction ns).toList = '.' :: c :: cs ∧ (∀ x ∈ c :: cs, x.isDigit = true) ∧
      nanoseconds (c :: cs) = ns := by
  have hl := pad_length 9 ns (by decide) h1
  have hz := trailing_zeros (pad 9 ns).toList
  rw [hl] at hz
  have hf : (fraction ns).toList = '.' :: ((pad 9 ns).toList.reverse.dropWhile (· = '0')).reverse := by
    simp [fraction, h0]
  generalize ((pad 9 ns).toList.reverse.dropWhile (· = '0')).reverse = ds at hz hf
  have hds : ds.length ≤ 9 := by
    have := congrArg List.length hz
    simp only [List.length_append, List.length_replicate] at this
    omega
  match ds, hz, hf, hds with
  | [], hz, _, _ =>
    have := pad_value 9 ns
    rw [← hz, List.nil_append, Rfc8259.digitsValue_eq, Nat.ofDigitChars_replicate_zero] at this
    omega
  | c :: cs, hz, hf, hds =>
    refine ⟨c, cs, hf, fun x hx => pad_isDigit 9 ns x (hz ▸ List.mem_append_left _ hx), ?_⟩
    rw [nanoseconds, List.take_append, List.take_of_length_le (by omega), List.take_replicate,
      Nat.min_eq_left (by omega), hz, pad_value]

/-- `seconds` reads the seconds and the fraction of a second that `LocalTime.text` writes, before a rest that starts
with neither a point nor a digit. -/
private theorem seconds_text {a b : Char} {second ns : Nat} (hs : digits? [a, b] = some second)
    (hn : ns < 1000000000) {r : List Char} (hr : ∀ c ∈ r.head?, c ≠ '.' ∧ c.isDigit = false) :
    seconds (':' :: a :: b :: ((fraction ns).toList ++ r)) = (second, ns, r) := by
  by_cases h0 : ns = 0
  · subst h0
    rw [show (fraction 0).toList = [] by simp [fraction], List.nil_append,
      seconds.eq_2 a b r second hs fun c t he => (hr '.' (by simp [he])).1 rfl]
  · obtain ⟨c, cs, hf, hd, hv⟩ := fraction_digits h0 hn
    have htw : r.takeWhile Char.isDigit = [] := by
      cases r with
      | nil => rfl
      | cons x xs => exact List.takeWhile_cons_of_neg (by simp [(hr x rfl).2])
    have hdw : r.dropWhile Char.isDigit = r := by
      cases r with
      | nil => rfl
      | cons x xs => exact List.dropWhile_cons_of_neg (by simp [(hr x rfl).2])
    have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem c hx)
    rw [hf, List.cons_append, List.cons_append, seconds.eq_1 a b second c _ hs, ite_eq_left (hd c List.mem_cons_self),
      List.takeWhile_append_of_pos hcs, htw, List.append_nil, List.dropWhile_append_of_pos hcs, hdw, hv]

/-- `offset?` reads the offset that `offset` writes as it. -/
private theorem offset?_text {o : Int} (h : o.natAbs < 24 * 60) : offset? (offset o).toList = some (o, []) := by
  unfold offset
  by_cases h0 : o = 0
  · subst h0
    rfl
  · obtain ⟨h₁, h₂, hh, eh⟩ := pad_two (n := o.natAbs / 60) (by omega)
    obtain ⟨m₁, m₂, hm, em⟩ := pad_two (n := o.natAbs % 60) (by omega)
    have hle : o.natAbs / 60 ≤ 23 ∧ o.natAbs % 60 ≤ 59 := by omega
    have hsum : o.natAbs / 60 * 60 + o.natAbs % 60 = o.natAbs := by omega
    by_cases hneg : o < 0
    · simp only [h0, hneg, ite_false, ite_true, String.toList_append, hh, hm, show "-".toList = ['-'] from rfl,
        show ":".toList = [':'] from rfl, List.cons_append, List.nil_append]
      rw [offset?.eq_3 _ _ _ _ _ _ (by decide) (by decide), eh, em, ite_eq_left (by decide)]
      dsimp only
      rw [ite_eq_left hle, ite_eq_left (by decide), hsum, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
    · simp only [h0, hneg, ite_false, String.toList_append, hh, hm, show "+".toList = ['+'] from rfl,
        show ":".toList = [':'] from rfl, List.cons_append, List.nil_append]
      rw [offset?.eq_3 _ _ _ _ _ _ (by decide) (by decide), eh, em, ite_eq_left (by decide)]
      dsimp only
      rw [ite_eq_left hle, ite_eq_right (by decide), hsum, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by omega, rfl⟩

/-- The offset that `offset` writes starts with neither a point nor a digit. -/
private theorem offset_head (o : Int) : ∀ c ∈ (offset o).toList.head?, c ≠ '.' ∧ c.isDigit = false := by
  unfold offset
  by_cases h0 : o = 0
  · simp [h0]
  · by_cases hneg : o < 0 <;> simp [h0, hneg, String.toList_append]

end Calendar

/-- No full date starts with digits and a character after them that is neither a digit nor `-`. -/
private theorem LocalDate.read?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hm : x ≠ '-')
    (ds : List Char) (hd : ∀ y ∈ ds, y.isDigit = true) : LocalDate.read? (ds ++ x :: t) = none := by
  rw [LocalDate.read?.eq_def]
  split
  · rename_i y₁ y₂ y₃ y₄ m₁ m₂ d₁ d₂ r heq
    have hy : Calendar.digits? [y₁, y₂, y₃, y₄] = none := by
      match ds, hd, heq with
      | [], _, heq =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
      | [_], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
      | [_, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, -, rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
      | [_, _, _], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, -, -, rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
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

private theorem LocalDate.read?_text (d : LocalDate) (r : List Char) :
    LocalDate.read? (d.text.toList ++ r) = some (d, r) := by
  obtain ⟨year, month, day, v⟩ := d
  have hv := v
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have hdim : daysInMonth year month ≤ 31 := by
    unfold daysInMonth
    split
    · split <;> omega
    · split <;> omega
  obtain ⟨y₁, y₂, y₃, y₄, hy, ey⟩ := Calendar.pad_four (n := year) (by omega)
  obtain ⟨m₁, m₂, hm, em⟩ := Calendar.pad_two (n := month) (by omega)
  obtain ⟨d₁, d₂, hd, ed⟩ := Calendar.pad_two (n := day) (by omega)
  simp only [LocalDate.text, String.toList_append, hy, hm, hd, show "-".toList = ['-'] from rfl, List.cons_append,
    List.nil_append, LocalDate.read?, ey, em, ed, dite_eq_left v]

private theorem LocalTime.read?_text (t : LocalTime) {r : List Char} (hr : ∀ c ∈ r.head?, c ≠ '.' ∧ c.isDigit = false) :
    LocalTime.read? (t.text.toList ++ r) = some (t, r) := by
  obtain ⟨hour, minute, second, ns, v⟩ := t
  have hv := v
  obtain ⟨h1, h2, h3, h4⟩ := hv
  obtain ⟨a₁, a₂, ha, ea⟩ := Calendar.pad_two (n := hour) (by omega)
  obtain ⟨b₁, b₂, hb, eb⟩ := Calendar.pad_two (n := minute) (by omega)
  obtain ⟨c₁, c₂, hc, ec⟩ := Calendar.pad_two (n := second) (by omega)
  simp only [LocalTime.text, String.toList_append, ha, hb, hc, show ":".toList = [':'] from rfl, List.cons_append,
    List.nil_append, LocalTime.read?, ea, eb, Calendar.seconds_text ec h4 hr, dite_eq_left v]

/-- No full date starts with the text of a time. -/
private theorem LocalDate.read?_time (t : LocalTime) (r : List Char) :
    LocalDate.read? (t.text.toList ++ r) = none := by
  simp only [LocalTime.text, String.toList_append, List.append_assoc, show ":".toList = [':'] from rfl,
    List.cons_append, List.nil_append]
  exact LocalDate.read?_digits _ (by decide) (by decide) _ (Calendar.pad_isDigit 2 t.hour)

/-- The grammar reads the text of a date or time as that date or time. -/
theorem DateTime.read?_text (d : DateTime) : DateTime.read? d.text.toList = some (d, []) := by
  cases d with
  | localDate dd =>
    have h := LocalDate.read?_text dd []
    rw [List.append_nil] at h
    simp only [DateTime.text, DateTime.read?, h]
  | localTime tt =>
    have h1 := LocalDate.read?_time tt []
    have h2 := LocalTime.read?_text tt (r := []) (by simp)
    rw [List.append_nil] at h1 h2
    simp only [DateTime.text, DateTime.read?, h1, h2, Option.map_some]
  | localDateTime dt =>
    obtain ⟨dd, tt⟩ := dt
    have h := LocalTime.read?_text tt (r := []) (by simp)
    rw [List.append_nil] at h
    simp only [DateTime.text, LocalDateTime.text, String.toList_append, show "T".toList = ['T'] from rfl,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [DateTime.read?, LocalDate.read?_text]
    simp only [show ('T' == 'T' || 'T' == 't' || 'T' == ' ') = true from rfl, ite_true, h,
      show Calendar.offset? [] = none from rfl]
  | offsetDateTime dt =>
    obtain ⟨dd, tt, o, ho⟩ := dt
    simp only [DateTime.text, OffsetDateTime.text, String.toList_append, show "T".toList = ['T'] from rfl,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [DateTime.read?, LocalDate.read?_text]
    simp only [show ('T' == 'T' || 'T' == 't' || 'T' == ' ') = true from rfl, ite_true,
      LocalTime.read?_text tt (Calendar.offset_head o), Calendar.offset?_text ho, dite_eq_left ho]

/-! ### What a reader of another format needs of the grammar -/

private theorem LocalDate.read?_length {s r : List Char} {d : LocalDate} (h : LocalDate.read? s = some (d, r)) :
    r.length < s.length := by
  unfold LocalDate.read? at h
  repeat' split at h
  all_goals (cases h; try (simp only [List.length_cons] <;> omega))

private theorem Calendar.seconds_length (s : List Char) : (Calendar.seconds s).2.2.length ≤ s.length := by
  unfold Calendar.seconds
  repeat' split
  all_goals first
    | (simp only [List.length_cons] <;> omega)
    | (rename_i t _ _
       have := (List.dropWhile_suffix (l := t) Char.isDigit).length_le
       simp only [List.length_cons]
       omega)
    | (simp; done)

private theorem LocalTime.read?_length {s r : List Char} {t : LocalTime} (h : LocalTime.read? s = some (t, r)) :
    r.length < s.length := by
  unfold LocalTime.read? at h
  split at h
  · rename_i r'
    have := Calendar.seconds_length r'
    repeat' split at h
    all_goals (cases h; try (simp only [List.length_cons] at * <;> omega))
  · cases h

private theorem Calendar.offset?_length {s r : List Char} {o : Int} (h : Calendar.offset? s = some (o, r)) :
    r.length < s.length := by
  unfold Calendar.offset? at h
  repeat' split at h
  all_goals (cases h; try (simp only [List.length_cons] <;> omega))

/-- What the grammar leaves of a text is shorter than the text. -/
theorem DateTime.read?_length {s r : List Char} {d : DateTime} (h : DateTime.read? s = some (d, r)) :
    r.length < s.length := by
  unfold DateTime.read? at h
  split at h
  · rename_i d' c r' hd
    have l1 := LocalDate.read?_length hd
    split at h
    · rename_i t u ht
      have l2 : u.length < r'.length := by
        split at ht
        · exact LocalTime.read?_length ht
        · cases ht
      split at h
      · rename_i o w ho
        have := Calendar.offset?_length ho
        split at h
        · cases h
          simp only [List.length_cons] at *
          omega
        · cases h
      · cases h
        simp only [List.length_cons] at *
        omega
    · cases h
      exact l1
  · rename_i d' hd
    cases h
    exact LocalDate.read?_length hd
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact LocalTime.read?_length hp

private theorem LocalDate.read?_none {c : Char} {t : List Char} (hc : c.isDigit = false) :
    LocalDate.read? (c :: t) = none := by
  unfold LocalDate.read?
  split
  · rename_i y₁ y₂ y₃ y₄ m₁ m₂ d₁ d₂ r heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp [Calendar.digits?, hc]
  · rfl

private theorem LocalTime.read?_none {c : Char} {t : List Char} (hc : c.isDigit = false) :
    LocalTime.read? (c :: t) = none := by
  unfold LocalTime.read?
  split
  · rename_i h₁ h₂ m₁ m₂ r heq
    simp only [List.cons.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp [Calendar.digits?, hc]
  · rfl

/-- No date or time starts with a character other than a digit. -/
theorem DateTime.read?_none {c : Char} {t : List Char} (hc : c.isDigit = false) : DateTime.read? (c :: t) = none := by
  unfold DateTime.read?
  rw [LocalDate.read?_none hc]
  simp [LocalTime.read?_none hc]

/-- No partial time starts with digits and a character after them that is neither a digit nor `:`. -/
private theorem LocalTime.read?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hc : x ≠ ':')
    (ds : List Char) (hd : ∀ y ∈ ds, y.isDigit = true) : LocalTime.read? (ds ++ x :: t) = none := by
  rw [LocalTime.read?.eq_def]
  split
  · rename_i h₁ h₂ m₁ m₂ r heq
    have hh : Calendar.digits? [h₁, h₂] = none := by
      match ds, hd, heq with
      | [], _, heq =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
      | [_], _, heq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        simp [Calendar.digits?, hx]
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

/-- No date or time starts with digits and a character after them that is none of a digit, `-` and `:`. -/
theorem DateTime.read?_digits {x : Char} (t : List Char) (hx : x.isDigit = false) (hm : x ≠ '-') (hc : x ≠ ':')
    (ds : List Char) (hd : ∀ y ∈ ds, y.isDigit = true) : DateTime.read? (ds ++ x :: t) = none := by
  unfold DateTime.read?
  rw [LocalDate.read?_digits t hx hm ds hd]
  simp [LocalTime.read?_digits t hx hc ds hd]

end ExactJSON
