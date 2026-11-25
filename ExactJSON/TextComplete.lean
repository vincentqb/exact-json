module

public import ExactJSON.SpecRender
public import ExactJSON.Nesting

public section

namespace ExactJSON

namespace Rfc8259

private def Stop (rest : List Char) : Prop := ∀ c t, rest = c :: t → isNumberChar c = false

private theorem isWs_of_ws {c : Char} (h : c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r') : isWs c = true := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem not_numberChar_of_ws {c : Char} (h : c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r') :
    isNumberChar c = false := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem skipWs_ws : ∀ {w : List Char} (rest : List Char), Ws w → skipWs (w ++ rest) = skipWs rest
  | [], _, _ => rfl
  | c :: w, rest, h => by
    have hc := isWs_of_ws (h c List.mem_cons_self)
    simp only [List.cons_append, skipWs, hc, ite_true]
    exact skipWs_ws rest (fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem stop_ws {w : List Char} (rest : List Char) (hw : Ws w) (hr : Stop rest) : Stop (w ++ rest) := by
  intro c t h
  cases w with
  | nil => exact hr c t h
  | cons d w =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact not_numberChar_of_ws (hw _ List.mem_cons_self)

private theorem stop_cons {c : Char} (t : List Char) (h : isNumberChar c = false) : Stop (c :: t) := by
  intro d u hdu
  simp only [List.cons.injEq] at hdu
  obtain ⟨rfl, -⟩ := hdu
  exact h

private theorem stop_nil : Stop [] := fun _ _ h => nomatch h

private theorem skipWs_head {c : Char} (t : List Char) (h : isWs c = false) : skipWs (c :: t) = c :: t := by
  simp [skipWs, h]

private theorem digit_numberChar {c : Char} (h : c.isDigit = true) : isNumberChar c = true := by
  simp [isNumberChar, h]

private theorem exponent_chars {e : List Char} {x : Option Int} (h : Exponent e x) : ∀ c ∈ e, isNumberChar c = true := by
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

private theorem number_chars {cs : List Char} {v : Value} (h : Number cs v) : ∀ c ∈ cs, isNumberChar c = true := by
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

private theorem number_head {cs : List Char} {v : Value} (h : Number cs v) :
    ∃ c t, cs = c :: t ∧ (c = '-' ∨ c.isDigit = true) := by
  obtain ⟨neg, whole, f, e, fr, ex, rfl, hw, -, -, -⟩ := h
  cases neg
  · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hw.1.1
    exact ⟨c, t ++ f ++ e, by simp, .inr (hw.1.2 c List.mem_cons_self)⟩
  · exact ⟨'-', whole ++ f ++ e, by simp, .inl rfl⟩

private theorem number_value {cs : List Char} {v : Value} (h : Number cs v) : numberValue cs = .ok v := by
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

private theorem value_number (f : Nat) {cs : List Char} {v : Value} (h : Number cs v) (rest : List Char)
    (hr : Stop rest) : value (f + 1) (cs ++ rest) = .ok (v, rest) := by
  have htext := number_chars h
  have hspan : (cs ++ rest).span isNumberChar = (cs, rest) := by
    have := span_loop_text isNumberChar cs rest [] htext hr
    simpa [List.span] using this
  have hval := number_value h
  obtain ⟨c, t, rfl, -⟩ := number_head h
  have hc := htext c List.mem_cons_self
  simp only [List.cons_append] at hspan ⊢
  unfold value
  split
  all_goals first
    | (rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq; simp [isNumberChar] at hc)
    | skip
  rw [hspan]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
  rw [hval]

private theorem chars_complete {t held : List Char} (h : Chars t held) :
    ∀ (rest acc : List Char), chars (t ++ '"' :: rest) acc = .ok (acc.reverse ++ held, rest) := by
  induction h with
  | nil => intro rest acc; simp [chars]
  | @plain c t held hlo hq hb _ ih =>
    intro rest acc
    rw [List.cons_append, chars.eq_5 _ _ _ hq (fun _ _ _ _ _ h _ => hb h) (fun _ _ h _ => hb h)]
    have hnlt : ¬ c.val < 32 := by
      intro hlt
      have := UInt32.lt_iff_toNat_lt.mp hlt
      simp only [UInt32.toNat_ofNat, Char.toNat] at this hlo
      omega
    simp [hnlt, ih]
  | @escape e c t held hu _ ih =>
    intro rest acc
    have heu : e ≠ 'u' := by rintro rfl; simp [unescape?] at hu
    rw [List.cons_append, List.cons_append, chars.eq_4 _ _ _ (fun _ _ _ _ _ h _ => heu h)]
    simp [hu, ih]
  | @unicode a b c d u t held hx hu _ ih =>
    intro rest acc
    simp only [List.cons_append]
    rw [chars.eq_3]
    have hu' : (decide (u < 55296) || decide (57344 ≤ u)) = true := by
      rcases hu with hu | hu <;> simp [hu]
    simp [hx, hu', ih]
  | @surrogates a b c d e f g h high low t held hx hlo1 hhi1 hy hlo2 hhi2 _ ih =>
    intro rest acc
    simp only [List.cons_append]
    rw [chars.eq_3]
    have h1 : ¬(high < 55296 ∨ 57344 ≤ high) := by omega
    simp [hx, hy, ih, h1, hhi1, hlo2, hhi2]

private theorem value_str (f : Nat) {k : List Char} {s : String} (h : Str k s) (rest : List Char) :
    value (f + 1) (k ++ rest) = .ok (.string s, rest) := by
  obtain ⟨t, held, rfl, hc, rfl⟩ := h
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [spec_value_quote, chars_complete hc rest []]
  simp

private theorem val_head {cs : List Char} {v : Value} (h : Val cs v) :
    ∃ c t, cs = c :: t ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' := by
  cases h with
  | null => exact ⟨'n', _, rfl, by decide⟩
  | true => exact ⟨'t', _, rfl, by decide⟩
  | false => exact ⟨'f', _, rfl, by decide⟩
  | number hn =>
    obtain ⟨c, t, rfl, hc⟩ := number_head hn
    have := head_ok_of_number c hc
    exact ⟨c, t, rfl, this.1, this.2.1, this.2.2.1⟩
  | string hs =>
    obtain ⟨t, held, rfl, -, -⟩ := hs
    exact ⟨'"', _, rfl, by decide⟩
  | emptyArray _ => exact ⟨'[', _, rfl, by decide⟩
  | array _ _ _ => exact ⟨'[', _, rfl, by decide⟩
  | emptyTable _ => exact ⟨'{', _, rfl, by decide⟩
  | table _ _ _ _ _ => exact ⟨'{', _, rfl, by decide⟩

private theorem elements_head {cs : List Char} {vs : List Value} (h : Elements cs vs) :
    ∃ c t, cs = c :: t ∧ isWs c = false ∧ c ≠ ']' := by
  cases h with
  | last hv =>
    obtain ⟨c, t, rfl, hc, hb, -⟩ := val_head hv
    exact ⟨c, t, rfl, hc, hb⟩
  | cons hv _ _ _ =>
    obtain ⟨c, t, rfl, hc, hb, -⟩ := val_head hv
    exact ⟨c, _, rfl, hc, hb⟩

private theorem members_head {cs : List Char} {ms : List (String × Value)} (h : Members cs ms) :
    ∃ t, cs = '"' :: t := by
  cases h with
  | last hk _ _ _ =>
    obtain ⟨t, held, rfl, -, -⟩ := hk
    exact ⟨_, rfl⟩
  | cons hk _ _ _ _ _ _ =>
    obtain ⟨t, held, rfl, -, -⟩ := hk
    exact ⟨_, rfl⟩

private theorem skipWs_val {cs : List Char} {v : Value} (h : Val cs v) (rest : List Char) :
    skipWs (cs ++ rest) = cs ++ rest := by
  obtain ⟨c, t, rfl, hc, -⟩ := val_head h
  rw [List.cons_append, skipWs_head _ hc]

private theorem value_open_array (f : Nat) {a : List Char} (Y : List Char) {c : Char} {t : List Char}
    (ha : Ws a) (hY : Y = c :: t) (hws : isWs c = false) (hb : c ≠ ']') :
    value (f + 1) ('[' :: (a ++ Y)) = elements f Y #[] := by
  have := spec_open_array f Y c t hY hws hb
  rw [spec_value_bracket] at this
  rw [spec_value_bracket, skipWs_ws _ ha]
  exact this

private theorem value_open_table (f : Nat) {a : List Char} (Y : List Char) {t : List Char}
    (ha : Ws a) (hY : Y = '"' :: t) : value (f + 1) ('{' :: (a ++ Y)) = members f Y #[] := by
  have := spec_open_table f Y t hY
  rw [spec_value_brace] at this
  rw [spec_value_brace, skipWs_ws _ ha]
  exact this

private theorem mem_eq_of_key {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b : String × Value}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact ih h.2 ha' hb' hab

private theorem table_sorted {ms sorted : List (String × Value)} (hperm : sorted.Perm ms)
    (hs : (sorted.map (·.1)).Pairwise (· < ·)) : (table ms).toOption = some (.table sorted.toArray) := by
  have hlt : sorted.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mp hs
  have hnd : (sorted.map (·.1)).Nodup := hs.imp Std.ne_of_lt
  have hnd' : (ms.map (·.1)).Nodup := ((hperm.map (·.1)).nodup_iff).mp hnd
  have hle := List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) ms
  have hmerge : ms.mergeSort (fun a b => decide (a.1 ≤ b.1)) = sorted := by
    refine List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 ≤ b.1) (fun a b ha hb hab hba => ?_)
      (hle.imp of_decide_eq_true) (hlt.imp Std.le_of_lt) ((List.mergeSort_perm ms _).trans hperm.symm)
    have ha' : a ∈ sorted := hperm.symm.subset ((List.mergeSort_perm ms _).subset ha)
    exact mem_eq_of_key hnd ha' hb (Std.le_antisymm hab hba)
  rw [spec_table]
  simp only [hnd', ite_true, hmerge]

private theorem stop_of_ws {w : List Char} (hw : Ws w) : Stop w := by
  have := stop_ws [] hw stop_nil
  rwa [List.append_nil] at this

mutual

private theorem val_complete : ∀ {cs : List Char} {v : Value}, Val cs v → ∀ (fuel : Nat) (rest : List Char),
    cs.length ≤ fuel → Stop rest → value fuel (cs ++ rest) = .ok (v, rest)
  | _, _, h, 0, _, hlen, _ => absurd hlen (by obtain ⟨c, t, rfl, -⟩ := val_head h; simp)
  | _, _, .null, _ + 1, _, _, _ => rfl
  | _, _, .true, _ + 1, _, _, _ => rfl
  | _, _, .false, _ + 1, _, _, _ => rfl
  | _, _, .number hn, f + 1, rest, _, hr => value_number f hn rest hr
  | _, _, .string hs, f + 1, rest, _, _ => value_str f hs rest
  | _, _, @Val.emptyArray w hw, f + 1, rest, _, _ => by
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [spec_value_bracket, skipWs_ws _ hw, skipWs_head _ (by decide)]
    rfl
  | _, _, @Val.array a cs b vs ha he hb, f + 1, rest, hlen, _ => by
    obtain ⟨c, t, hct, hc, hcb⟩ := elements_head he
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [value_open_array f _ ha (by rw [hct, List.cons_append]) hc hcb]
    simp only [List.length_cons, List.length_append] at hlen
    have h := elements_complete he f b rest #[] (by omega) hb
    rw [List.append_assoc] at h
    rw [h]
    rfl
  | _, _, @Val.emptyTable w hw, f + 1, rest, _, _ => by
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [spec_value_brace, skipWs_ws _ hw, skipWs_head _ (by decide)]
    rfl
  | _, _, @Val.table a cs b ms sorted ha hm hb hperm hs, f + 1, rest, hlen, _ => by
    obtain ⟨t, hct⟩ := members_head hm
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [value_open_table f _ ha (by rw [hct, List.cons_append])]
    simp only [List.length_cons, List.length_append] at hlen
    have h := members_complete hm f b rest #[] (by omega) hb
    rw [List.append_assoc] at h
    simp only [List.nil_append, table_sorted hperm hs, Option.map_some] at h
    exact toOption_eq_some.mp h

private theorem elements_complete : ∀ {cs : List Char} {vs : List Value}, Elements cs vs →
    ∀ (fuel : Nat) (b rest : List Char) (acc : Array Value), cs.length + 1 ≤ fuel → Ws b →
      elements fuel (cs ++ b ++ ']' :: rest) acc = .ok (.array ⟨acc.toList ++ vs⟩, rest)
  | _, _, _, 0, _, _, _, hlen, _ => absurd hlen (by omega)
  | _, _, @Elements.last cs v hv, f + 1, b, rest, acc, hlen, hb => by
    rw [List.append_assoc, elements.eq_2, val_complete hv f (b ++ ']' :: rest) (by omega) (stop_ws _ hb (stop_cons _ rfl))]
    simp only
    rw [skipWs_ws _ hb, skipWs_head _ (by decide)]
    simp [array_push_eq]
  | _, _, @Elements.cons cs a b' rest' v vs hv ha hb' he, f + 1, b, rest, acc, hlen, hb => by
    simp only [List.append_assoc, List.cons_append]
    simp only [List.length_append, List.length_cons] at hlen
    rw [elements.eq_2, val_complete hv f _ (by omega) (stop_ws _ ha (stop_cons _ rfl))]
    simp only
    rw [skipWs_ws _ ha, skipWs_head _ (by decide)]
    simp only
    obtain ⟨c, t, hct, hc, -⟩ := elements_head he
    rw [skipWs_ws _ hb', show skipWs (rest' ++ (b ++ ']' :: rest)) = rest' ++ (b ++ ']' :: rest) from by
      rw [hct, List.cons_append, skipWs_head _ hc]]
    have h := elements_complete he f b rest (acc.push v) (by omega) hb
    rw [List.append_assoc] at h
    rw [h]
    simp [array_push_eq]

private theorem members_complete : ∀ {cs : List Char} {ms : List (String × Value)}, Members cs ms →
    ∀ (fuel : Nat) (b rest : List Char) (acc : Array (String × Value)), cs.length + 1 ≤ fuel → Ws b →
      (members fuel (cs ++ b ++ '}' :: rest) acc).toOption = (table (acc.toList ++ ms)).toOption.map (·, rest)
  | _, _, _, 0, _, _, _, hlen, _ => absurd hlen (by omega)
  | _, _, @Members.last k a b' cs key v hk ha hb' hv, f + 1, b, rest, acc, hlen, hb => by
    obtain ⟨kt, held, rfl, hc, rfl⟩ := hk
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [members.eq_2, chars_complete hc]
    simp only [List.reverse_nil, List.nil_append]
    rw [skipWs_ws _ ha, skipWs_head _ (by decide)]
    simp only
    rw [skipWs_ws _ hb', skipWs_val hv]
    rw [val_complete hv f _ (by omega) (stop_ws _ hb (stop_cons _ rfl))]
    simp only
    rw [skipWs_ws _ hb, skipWs_head _ (by decide)]
    simp only [Array.toList_push]
    cases table (acc.toList ++ [(String.ofList held, v)]) <;> rfl
  | _, _, @Members.cons k a b' cs c d rest' key v ms hk ha hb' hv hc hd hm, f + 1, b, rest, acc, hlen, hb => by
    obtain ⟨kt, held, rfl, hch, rfl⟩ := hk
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rw [members.eq_2, chars_complete hch]
    simp only [List.reverse_nil, List.nil_append]
    rw [skipWs_ws _ ha, skipWs_head _ (by decide)]
    simp only
    rw [skipWs_ws _ hb', skipWs_val hv]
    rw [val_complete hv f _ (by omega) (stop_ws _ hc (stop_cons _ rfl))]
    simp only
    rw [skipWs_ws _ hc, skipWs_head _ (by decide)]
    simp only
    obtain ⟨t, ht⟩ := members_head hm
    rw [skipWs_ws _ hd, show skipWs (rest' ++ (b ++ '}' :: rest)) = rest' ++ (b ++ '}' :: rest) from by
      rw [ht, List.cons_append, skipWs_head _ (by decide)]]
    have h := members_complete hm f b rest (acc.push (String.ofList held, v)) (by omega) hb
    rw [List.append_assoc] at h
    rw [h]
    simp

end

end Rfc8259

theorem Rfc8259.read_complete (s : String) (v : Value) (h : Rfc8259.Text s.toList v) : Rfc8259.read? s = some v := by
  obtain ⟨a, b, c, hs, ha, hv, hc⟩ := h
  have hlen := length_le_utf8ByteSize s
  rw [hs] at hlen
  simp only [List.length_append] at hlen
  have hend : Rfc8259.skipWs c = [] := by
    have := Rfc8259.skipWs_ws [] hc
    rwa [List.append_nil] at this
  unfold Rfc8259.read? Rfc8259.read
  rw [hs, List.append_assoc, Rfc8259.skipWs_ws _ ha, Rfc8259.skipWs_val hv,
    Rfc8259.val_complete hv _ c (by omega) (Rfc8259.stop_of_ws hc)]
  simp only [hend]
  rfl

end ExactJSON
