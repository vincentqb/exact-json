module

public import ExactJSON.Text
public import ExactJSON.NumberText
public import ExactJSON.DecimalText
public import ExactJSON.ValueLaws

public section

namespace ExactJSON

universe u

theorem array_push_eq {α : Type} (acc : Array α) (x : α) : acc.push x = ⟨acc.toList ++ [x]⟩ := by
  cases acc
  simp [Array.push]

def RestOk (rest : List Char) : Prop :=
  rest = [] ∨ ∃ c t, rest = c :: t ∧ (c = ',' ∨ c = ']' ∨ c = '}')

theorem RestOk.skipWs {rest : List Char} (h : RestOk rest) : Rfc8259.skipWs rest = rest := by
  rcases h with rfl | ⟨c, t, rfl, hc⟩
  · rfl
  · rcases hc with rfl | rfl | rfl <;> rfl

private theorem RestOk.not_numberChar {rest : List Char} (h : RestOk rest) :
    ∀ c t, rest = c :: t → Rfc8259.isNumberChar c = false := by
  intro c t hct
  rcases h with rfl | ⟨d, u, rfl, hd⟩
  · cases hct
  · cases hct
    rcases hd with rfl | rfl | rfl <;> rfl

private theorem skipWs_cons (c : Char) (t : List Char) (h : Rfc8259.isWs c = false) :
    Rfc8259.skipWs (c :: t) = c :: t := by
  simp [Rfc8259.skipWs, h]

private theorem span_text (text rest : List Char) (htext : ∀ c ∈ text, Rfc8259.isNumberChar c = true)
    (hrest : RestOk rest) : (text ++ rest).span Rfc8259.isNumberChar = (text, rest) := by
  have := span_loop_text Rfc8259.isNumberChar text rest [] htext hrest.not_numberChar
  simpa [List.span] using this

private theorem hexValue?_hexChar : ∀ n, n < 16 → Rfc8259.hexValue? (hexChar n) = some n := by decide

private theorem mustEscape_lt {c : Char} (h : mustEscape c = true) : c.toNat < 0x2030 := by
  simp only [mustEscape, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private theorem not_lt_of_mustEscape {c : Char} (h : mustEscape c = false) : ¬ c.val < 32 := by
  intro hlt
  have hl := UInt32.lt_iff_toNat_lt.mp hlt
  have : c.toNat < 32 := by simpa using hl
  simp only [mustEscape, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact h.1.1.1 this

private theorem hex4?_escape (c : Char) (h : c.toNat < 0x10000) :
    Rfc8259.hex4? (hexChar (c.toNat / 4096 % 16)) (hexChar (c.toNat / 256 % 16)) (hexChar (c.toNat / 16 % 16))
      (hexChar (c.toNat % 16)) = some c.toNat := by
  simp only [Rfc8259.hex4?, hexValue?_hexChar _ (Nat.mod_lt _ (by decide))]
  simp
  omega

private theorem spec_chars_escape : ∀ (t rest acc : List Char),
    Rfc8259.chars (escapeList t ++ '"' :: rest) acc = .ok (acc.reverse ++ t, rest)
  | [], rest, acc => by simp [escapeList_nil, Rfc8259.chars]
  | c :: t, rest, acc => by
    have ih := spec_chars_escape t rest
    rw [escapeList_cons, List.append_assoc]
    unfold pushChar
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i _ h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i h1 h2 h3
      have n1 : c ≠ '"' := fun e => h1 (by simp [e])
      have n2 : c ≠ '\\' := fun e => h2 (by simp [e])
      have n3 : ¬ c.val < 32 := not_lt_of_mustEscape (by simpa using h3)
      simp only [String.toList_push, String.toList_empty, List.nil_append, List.singleton_append]
      rw [Rfc8259.chars.eq_5 _ _ _ (by simpa using n1) (by intro a b d e r h; simp_all)
        (by intro e r h; simp_all)]
      simp [n3, ih]
    rename_i h1 h2 h3
    have hm : mustEscape c = true := by simpa using h3
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    split
    · rename_i h
      have := beq_iff_eq.mp h
      subst this
      simp [Rfc8259.chars, Rfc8259.unescape?, ih]
    · have hc : c.toNat < 0x2030 := mustEscape_lt hm
      simp only [String.toList_push, String.toList_append, List.append_assoc, List.cons_append]
      have hu : "\\u".toList = ['\\', 'u'] := by decide
      rw [hu]
      simp only [List.cons_append, List.nil_append, String.toList_empty]
      rw [Rfc8259.chars.eq_3, hex4?_escape c (by omega)]
      have hlt : (decide (c.toNat < 0xD800) || decide (0xE000 ≤ c.toNat)) = true := by
        simp
        omega
      simp only [hlt, ite_true, Char.ofNat_toNat, ih]
      simp

private theorem render_integer_toList (n : Int) : (Value.render (.integer n)).toList = (toString n).toList := by
  simp [Value.render, Value.renderTo, intText_eq]

private theorem render_decimal_toList (d : Decimal) : (Value.render (.decimal d)).toList = d.text.toList := by
  simp [Value.render, Value.renderTo]

private theorem spec_value_numberText (f : Nat) (text rest : List Char)
    (htext : ∀ c ∈ text, Rfc8259.isNumberChar c = true) (hne : text ≠ []) (hrest : RestOk rest) :
    Rfc8259.value (f + 1) (text ++ rest) =
      match Rfc8259.numberValue text with
      | .ok v => .ok (v, rest)
      | .error e => .error (e, text ++ rest) := by
  have hspan := span_text text rest htext hrest
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := htext c (by simp)
  simp only [List.cons_append] at hspan ⊢
  unfold Rfc8259.value
  split
  all_goals first
    | (rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq; simp [Rfc8259.isNumberChar] at hc)
    | skip
  rw [hspan]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
  cases Rfc8259.numberValue (c :: t) <;> rfl

private theorem spec_value_number (f : Nat) {cs : List Char} {v : Value} (h : Rfc8259.Number cs v) {rest : List Char}
    (hrest : RestOk rest) : Rfc8259.value (f + 1) (cs ++ rest) = .ok (v, rest) := by
  obtain ⟨c, t, ht, -⟩ := Rfc8259.number_head h
  rw [spec_value_numberText f cs rest (Rfc8259.number_chars h) (ht ▸ List.cons_ne_nil c t) hrest,
    Rfc8259.number_value h]

theorem toOption_eq_some {ε α : Type} {x : Except ε α} {a : α} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

theorem head_ok_of_number (c : Char) (h : c = '-' ∨ c.isDigit = true) :
    Rfc8259.isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' := by
  rcases h with rfl | h
  · decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Rfc8259.isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; simp at h)
    all_goals (rintro rfl; simp at h)

private theorem render_head (v : Value) : ∃ c t, (Value.render v).toList = c :: t ∧
    Rfc8259.isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' := by
  cases v with
  | null => exact ⟨'n', _, Value.text_null, by decide⟩
  | string s => exact ⟨'"', _, Value.text_string s, by decide⟩
  | integer n =>
    obtain ⟨c, t, ht, hk⟩ := Rfc8259.number_head (integer_number n)
    exact ⟨c, t, by rw [render_integer_toList, ht], head_ok_of_number c hk⟩
  | decimal d =>
    obtain ⟨c, t, ht, hk⟩ := Rfc8259.number_head (decimal_number d)
    exact ⟨c, t, by rw [render_decimal_toList, ht], head_ok_of_number c hk⟩
  | boolean b => cases b <;> exact ⟨_, _, Value.text_boolean _, by decide⟩
  | array items =>
    cases items with
    | mk items => exact ⟨'[', _, Value.text_array items, by decide⟩
  | table members => exact ⟨'{', _, Value.text_table members, by decide⟩

private theorem render_length_pos (v : Value) : 0 < (Value.render v).toList.length := by
  obtain ⟨c, t, h, -⟩ := render_head v
  rw [h]
  simp

private theorem skipWs_render (v : Value) (rest : List Char) :
    Rfc8259.skipWs ((Value.render v).toList ++ rest) = (Value.render v).toList ++ rest := by
  obtain ⟨c, t, h, hws, -⟩ := render_head v
  rw [h, List.cons_append, skipWs_cons _ _ hws]

theorem spec_value_quote (f : Nat) (r : List Char) :
    Rfc8259.value (f + 1) ('"' :: r) =
      match Rfc8259.chars r [] with
      | .ok (cs, after) => .ok (.string (String.ofList cs), after)
      | .error e => .error e := by
  unfold Rfc8259.value
  rfl

theorem spec_value_bracket (f : Nat) (r : List Char) :
    Rfc8259.value (f + 1) ('[' :: r) =
      match Rfc8259.skipWs r with
      | ']' :: after => .ok (.array #[], after)
      | first => Rfc8259.elements f first #[] := by
  unfold Rfc8259.value
  rfl

theorem spec_value_brace (f : Nat) (r : List Char) :
    Rfc8259.value (f + 1) ('{' :: r) =
      match Rfc8259.skipWs r with
      | '}' :: after => .ok (.table .nil, after)
      | first => Rfc8259.members f first #[] := by
  unfold Rfc8259.value
  rfl

private theorem restOk_close (c : Char) (rest : List Char) (h : c = ',' ∨ c = ']' ∨ c = '}') : RestOk (c :: rest) :=
  .inr ⟨c, rest, rfl, h⟩

private theorem itemsText_head (v : Value) (vs : List Value) : ∃ c t, Value.itemsText (v :: vs) = c :: t ∧
    Rfc8259.isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' := by
  obtain ⟨c, t, h, hc⟩ := render_head v
  cases vs with
  | nil => exact ⟨c, t, by rw [Value.itemsText_singleton, h], hc⟩
  | cons w ws => exact ⟨c, _, by rw [Value.itemsText_cons, h, List.cons_append], hc⟩

theorem spec_open_array (f : Nat) (X : List Char) (c : Char) (t : List Char) (hX : X = c :: t)
    (hws : Rfc8259.isWs c = false) (hb : c ≠ ']') : Rfc8259.value (f + 1) ('[' :: X) = Rfc8259.elements f X #[] := by
  subst hX
  rw [spec_value_bracket, skipWs_cons _ _ hws]
  split
  · rename_i heq
    simp only [List.cons.injEq] at heq
    exact absurd heq.1 hb
  · rfl

theorem spec_open_table (f : Nat) (X : List Char) (t : List Char) (hX : X = '"' :: t) :
    Rfc8259.value (f + 1) ('{' :: X) = Rfc8259.members f X #[] := by
  subst hX
  rw [spec_value_brace, skipWs_cons _ _ (by decide)]
  rfl

theorem pairwise_lt_of_neighboursDistinct : ∀ {l : List (String × Value)},
    l.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) → Rfc8259.neighboursDistinct l = true →
    l.Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: rest, hs, hn => by
    simp only [Rfc8259.neighboursDistinct, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    have ih := pairwise_lt_of_neighboursDistinct hs.of_cons hn.2
    have hab : a.1 < b.1 := Std.lt_of_le_of_ne (of_decide_eq_true (List.rel_of_pairwise_cons hs List.mem_cons_self)) hn.1
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact Std.lt_trans hab (List.rel_of_pairwise_cons ih hc)

/-- The reader's table of members that a table's members are a permutation of is that table. -/
theorem table_perm {ms : List (String × Value)} {t : Members none} (hperm : t.toList.Perm ms) :
    Rfc8259.table ms = .ok (.table t) := by
  have hlt : t.toList.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mp (Members.toList_sorted t)
  have hle := List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) ms
  have hmerge : ms.mergeSort (fun a b => decide (a.1 ≤ b.1)) = t.toList := by
    refine List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 ≤ b.1) (fun a b ha hb hab hba => ?_)
      (hle.imp of_decide_eq_true) (hlt.imp Std.le_of_lt) ((List.mergeSort_perm ms _).trans hperm.symm)
    have ha' : a ∈ t.toList := hperm.symm.subset ((List.mergeSort_perm ms _).subset ha)
    exact eq_of_mem_of_key (Members.toList_nodup t) ha' hb (Std.le_antisymm hab hba)
  simp only [Rfc8259.table, hmerge, neighboursDistinct_of_pairwise hlt, ite_true, Members.ofSorted_toList]

private theorem membersText_head (k : String) (v : Value) (ms : List (String × Value)) :
    ∃ t, Value.membersText ((k, v) :: ms) = '"' :: t := by
  cases ms with
  | nil => exact ⟨_, by rw [Value.membersText_singleton, Value.memberText]⟩
  | cons m ms => exact ⟨_, by rw [Value.membersText_cons, Value.memberText, List.cons_append]⟩

mutual

private theorem spec_render : (v : Value) → ∀ (fuel : Nat) (rest : List Char), RestOk rest →
    (Value.render v).toList.length ≤ fuel →
    (Rfc8259.value fuel ((Value.render v).toList ++ rest)).toOption = some (v, rest)
  | v, 0, _, _, hlen => absurd hlen (by have := render_length_pos v; omega)
  | .null, f + 1, rest, _, _ => by
    rw [Value.text_null]
    rfl
  | .boolean b, f + 1, rest, _, _ => by
    cases b <;> (rw [Value.text_boolean]; rfl)
  | .string str, f + 1, rest, _, _ => by
    rw [Value.text_string]
    simp only [List.cons_append, List.append_assoc]
    rw [spec_value_quote, spec_chars_escape]
    simp [Except.toOption]
  | .integer n, f + 1, rest, hrest, _ => by
    rw [render_integer_toList, spec_value_number f (integer_number n) hrest]
    rfl
  | .decimal d, f + 1, rest, hrest, _ => by
    rw [render_decimal_toList, spec_value_number f (decimal_number d) hrest]
    rfl
  | .array ⟨[]⟩, f + 1, rest, _, _ => by
    rw [Value.text_array]
    simp only [Value.itemsText, Value.renderItems, String.toList_empty, List.nil_append, List.cons_append]
    rw [spec_value_bracket]
    simp [Rfc8259.skipWs, Except.toOption]
    rfl
  | .array ⟨v :: vs⟩, f + 1, rest, hrest, hlen => by
    rw [Value.text_array] at hlen ⊢
    simp only [List.length_cons, List.length_append] at hlen
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    obtain ⟨c, t, hct, hws, hb, -, -⟩ := itemsText_head v vs
    rw [spec_open_array f _ c (t ++ ']' :: rest) (by rw [hct, List.cons_append]) hws hb,
      spec_elements (v :: vs) f rest #[] (by simp) hrest (by omega)]
    rfl
  | .table .nil, f + 1, rest, _, _ => by
    rw [Value.text_table]
    simp only [Members.toList, Value.membersText, List.nil_append, List.cons_append]
    rw [spec_value_brace]
    simp [Rfc8259.skipWs, Except.toOption]
    rfl
  | .table (.cons k h v ms), f + 1, rest, hrest, hlen => by
    rw [Value.text_table] at hlen ⊢
    simp only [List.length_cons, List.length_append] at hlen
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    obtain ⟨t, ht⟩ := membersText_head k v ms.toList
    rw [spec_open_table f _ (t ++ '}' :: rest) (by rw [Members.toList, ht, List.cons_append]),
      spec_members (.cons k h v ms) f rest #[] (by simp) hrest (by omega)]
    simp [table_perm (List.Perm.refl _), Except.toOption]

private theorem spec_elements : (items : List Value) → ∀ (fuel : Nat) (rest : List Char) (acc : Array Value),
    items ≠ [] → RestOk rest → (Value.itemsText items).length + 1 ≤ fuel →
    (Rfc8259.elements fuel (Value.itemsText items ++ ']' :: rest) acc).toOption =
      some (.array ⟨acc.toList ++ items⟩, rest)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | _ :: _, 0, _, _, _, _, hlen => absurd hlen (by omega)
  | [v], f + 1, rest, acc, _, hrest, hlen => by
    rw [Value.itemsText_singleton] at hlen ⊢
    have ih := spec_render v f (']' :: rest) (restOk_close _ _ (by simp)) (by omega)
    rw [Rfc8259.elements.eq_2]
    cases hval : Rfc8259.value f ((Value.render v).toList ++ ']' :: rest) with
    | error e =>
      rw [hval] at ih
      simp [Except.toOption] at ih
    | ok p =>
      obtain ⟨w, r⟩ := p
      rw [hval] at ih
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at ih
      obtain ⟨rfl, rfl⟩ := ih
      simp only
      rw [skipWs_cons ']' rest (by decide)]
      simp [Except.toOption, array_push_eq]
  | v :: w :: ws, f + 1, rest, acc, _, hrest, hlen => by
    rw [Value.itemsText_cons] at hlen ⊢
    simp only [List.length_append, List.length_cons] at hlen
    simp only [List.append_assoc, List.cons_append]
    have ih := spec_render v f (',' :: (Value.itemsText (w :: ws) ++ ']' :: rest)) (restOk_close _ _ (by simp))
      (by omega)
    rw [Rfc8259.elements.eq_2]
    cases hval : Rfc8259.value f ((Value.render v).toList ++ ',' :: (Value.itemsText (w :: ws) ++ ']' :: rest)) with
    | error e =>
      rw [hval] at ih
      simp [Except.toOption] at ih
    | ok p =>
      obtain ⟨u, r⟩ := p
      rw [hval] at ih
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at ih
      obtain ⟨rfl, rfl⟩ := ih
      obtain ⟨c, t, hct, hws, -⟩ := itemsText_head w ws
      simp only
      rw [skipWs_cons ',' _ (by decide)]
      simp only
      rw [show Rfc8259.skipWs (Value.itemsText (w :: ws) ++ ']' :: rest) =
          Value.itemsText (w :: ws) ++ ']' :: rest from by rw [hct, List.cons_append, skipWs_cons _ _ hws],
        spec_elements (w :: ws) f rest (acc.push u) (by simp) hrest (by omega)]
      simp

private theorem spec_members {lo : Option String} : (members : Members lo) → ∀ (fuel : Nat) (rest : List Char)
    (acc : Array (String × Value)), members ≠ .nil → RestOk rest →
    (Value.membersText members.toList).length + 1 ≤ fuel →
    (Rfc8259.members fuel (Value.membersText members.toList ++ '}' :: rest) acc).toOption =
      (Rfc8259.table (acc.toList ++ members.toList)).toOption.map (·, rest)
  | .nil, _, _, _, hne, _, _ => absurd rfl hne
  | .cons .., 0, _, _, _, _, hlen => absurd hlen (by omega)
  | .cons k _ v .nil, f + 1, rest, acc, _, hrest, hlen => by
    simp only [Members.toList] at hlen ⊢
    rw [Value.membersText_singleton] at hlen ⊢
    simp only [Value.memberText, List.length_cons, List.length_append] at hlen
    simp only [Value.memberText, List.cons_append, List.append_assoc]
    have ih := spec_render v f ('}' :: rest) (restOk_close _ _ (by simp)) (by omega)
    rw [Rfc8259.members.eq_2, spec_chars_escape]
    simp only [List.reverse_nil, List.nil_append]
    rw [skipWs_cons ':' _ (by decide)]
    simp only
    rw [skipWs_render]
    cases hval : Rfc8259.value f ((Value.render v).toList ++ '}' :: rest) with
    | error e =>
      rw [hval] at ih
      simp [Except.toOption] at ih
    | ok p =>
      obtain ⟨w, r⟩ := p
      rw [hval] at ih
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at ih
      obtain ⟨rfl, rfl⟩ := ih
      simp only
      rw [skipWs_cons '}' rest (by decide)]
      simp only [String.ofList_toList, Array.toList_push]
      cases Rfc8259.table (acc.toList ++ [(k, w)]) <;> rfl
  | .cons k _ v (.cons k' h' v' ms), f + 1, rest, acc, _, hrest, hlen => by
    simp only [Members.toList] at hlen ⊢
    rw [Value.membersText_cons] at hlen ⊢
    simp only [Value.memberText, List.length_cons, List.length_append] at hlen
    simp only [Value.memberText, List.cons_append, List.append_assoc]
    have ih := spec_render v f (',' :: (Value.membersText ((k', v') :: ms.toList) ++ '}' :: rest))
      (restOk_close _ _ (by simp)) (by omega)
    rw [Rfc8259.members.eq_2, spec_chars_escape]
    simp only [List.reverse_nil, List.nil_append]
    rw [skipWs_cons ':' _ (by decide)]
    simp only
    rw [skipWs_render]
    cases hval : Rfc8259.value f ((Value.render v).toList ++ ',' ::
        (Value.membersText ((k', v') :: ms.toList) ++ '}' :: rest)) with
    | error e =>
      rw [hval] at ih
      simp [Except.toOption] at ih
    | ok p =>
      obtain ⟨w, r⟩ := p
      rw [hval] at ih
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at ih
      obtain ⟨rfl, rfl⟩ := ih
      simp only
      rw [skipWs_cons ',' _ (by decide)]
      simp only
      obtain ⟨t, ht⟩ := membersText_head k' v' ms.toList
      have ih' := spec_members (.cons k' h' v' ms) f rest (acc.push (k, w)) (by simp) hrest
        (by simp only [Members.toList]; omega)
      simp only [Members.toList] at ih'
      rw [show Rfc8259.skipWs (Value.membersText ((k', v') :: ms.toList) ++ '}' :: rest) =
            Value.membersText ((k', v') :: ms.toList) ++ '}' :: rest from by
              rw [ht, List.cons_append, skipWs_cons _ _ (by decide)],
          String.ofList_toList, ih']
      simp

end
private theorem length_ofList_le_utf8ByteSize (l : List Char) : l.length ≤ (String.ofList l).utf8ByteSize := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have := Char.utf8Size_pos c
    simp only [List.length_cons]
    omega

theorem length_le_utf8ByteSize (s : String) : s.toList.length ≤ s.utf8ByteSize := by
  have := length_ofList_le_utf8ByteSize s.toList
  rwa [String.ofList_toList] at this

/-- The rendering of a value holds that value. -/
theorem read?_render (v : Value) : Rfc8259.read? v.render = some v := by
  have hlen := length_le_utf8ByteSize v.render
  have h := spec_render v (2 * v.render.utf8ByteSize + 2) [] (.inl rfl) (by omega)
  rw [List.append_nil] at h
  unfold Rfc8259.read? Rfc8259.read
  have hs : Rfc8259.skipWs v.render.toList = v.render.toList := by
    have := skipWs_render v []
    rwa [List.append_nil] at this
  rw [hs, toOption_eq_some.mp h]
  rfl

end ExactJSON
