module

public import ExactYAML.Grammar
public import ExactYAML.Lex
public import ExactYAML.ReadLaws
public import ExactJSON.GrammarLaws
public import ExactJSON.Canonical
meta import ExactJSON.Kill

/-!
Every text that ExactJSON reads as JSON is a YAML text of the subset that holds the same value (`holds_of_json`), so
the reader reads it as ExactJSON does (`read_json`).
The white space before the JSON value is blank lines, then white space on the value's line; a line break comes only
in white space, which a token or the end follows, so no line starts with a marker and the text is one document; and
the value is a flow node at the top: `null`, `true`, `false` and numbers are plain scalars that the core schema
resolves as JSON reads them, strings are double-quoted scalars, which read JSON's escapes as JSON does, and arrays and
objects are flow sequences and mappings.
-/

public section

namespace ExactJSON.YAML

/-! ### Characters -/

private theorem break_cases {x : Char} (h : breakChar x = true) : x = '\n' ∨ x = '\r' := by
  simpa [breakChar] using h

private theorem white_cases {x : Char} (h : white x = true) : x = ' ' ∨ x = '\t' := by
  simpa [white] using h

/-- A character of JSON's white space is white or a line break. -/
private theorem ws_char {x : Char} (h : x = ' ' ∨ x = '\t' ∨ x = '\n' ∨ x = '\r') :
    white x = true ∨ breakChar x = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem ws_tail {x : Char} {w : List Char} (h : Rfc8259.Ws (x :: w)) : Rfc8259.Ws w :=
  fun c hc => h c (List.mem_cons_of_mem _ hc)

private theorem digit_cases {x : Char} (h : x.isDigit = true) :
    x = '0' ∨ x = '1' ∨ x = '2' ∨ x = '3' ∨ x = '4' ∨ x = '5' ∨ x = '6' ∨ x = '7' ∨ x = '8' ∨ x = '9' := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ x.toNat := h.1
  have h2 : x.toNat ≤ 57 := h.2
  have key : ∀ n, x.toNat = n → x = Char.ofNat n := fun n hn => by rw [← hn, Char.ofNat_toNat]
  have : x.toNat = 48 ∨ x.toNat = 49 ∨ x.toNat = 50 ∨ x.toNat = 51 ∨ x.toNat = 52 ∨ x.toNat = 53 ∨
    x.toNat = 54 ∨ x.toNat = 55 ∨ x.toNat = 56 ∨ x.toNat = 57 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [key _ h] <;> decide

/-! ### Markers -/

private theorem marker_cons {y : Char} {s : List Char} (h1 : y ≠ '-') (h2 : y ≠ '.') :
    marker (y :: s) = false := by
  match s with
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => simp [marker, h1, h2]

private theorem marker_ws {y : Char} {s : List Char} (h : y = ' ' ∨ y = '\t' ∨ y = '\n' ∨ y = '\r') :
    marker (y :: s) = false := by
  apply marker_cons <;> rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem marker_dash {z : Char} {s : List Char} (hz : z ≠ '-') : marker ('-' :: z :: s) = false := by
  match s with
  | [] => rfl
  | c :: r => simp [marker, hz]

/-- A closing bracket or a separator. -/
private abbrev Closer (y : Char) : Prop := y = ']' ∨ y = '}' ∨ y = ',' ∨ y = ':'

private theorem marker_closer {y : Char} {s : List Char} (hy : Closer y) : marker (y :: s) = false :=
  marker_cons (by rcases hy with rfl | rfl | rfl | rfl <;> decide) (by rcases hy with rfl | rfl | rfl | rfl <;> decide)

private theorem closer_break {y : Char} (hy : Closer y) : breakChar y = false := by
  rcases hy with rfl | rfl | rfl | rfl <;> rfl

/-! ### White space -/

/-- Spaces and tabs only. -/
private abbrev AllWhite (p : List Char) : Prop := ∀ x ∈ p, white x = true

/-- JSON's white space is spaces and tabs, or spaces and tabs, a line break, and white space. -/
private theorem ws_split : ∀ {w : List Char}, Rfc8259.Ws w →
    AllWhite w ∨ ∃ p x r, w = p ++ x :: r ∧ AllWhite p ∧ breakChar x = true ∧ Rfc8259.Ws r
  | [], _ => .inl fun _ h => nomatch h
  | x :: w, h => by
    rcases ws_char (h x List.mem_cons_self) with hx | hx
    · rcases ws_split (ws_tail h) with hw | ⟨p, y, r, rfl, hp, hy, hr⟩
      · exact .inl fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hx
          · exact hw c hc
      · refine .inr ⟨x :: p, y, r, rfl, fun c hc => ?_, hy, hr⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hx
        · exact hp c hc
    · exact .inr ⟨[], x, w, rfl, (fun _ h => nomatch h), hx, ws_tail h⟩

/-- Induction on JSON's white space, a line at a time. -/
private theorem ws_induction {P : List Char → Prop} (white_case : ∀ p, AllWhite p → P p)
    (break_case : ∀ p x r, AllWhite p → breakChar x = true → Rfc8259.Ws r → P r → P (p ++ x :: r)) :
    ∀ (w : List Char), Rfc8259.Ws w → P w
  | w, h =>
    match ws_split h with
    | .inl hw => white_case w hw
    | .inr ⟨p, x, r, he, hp, hx, hr⟩ => by
      have : r.length < w.length := by rw [he]; simp; omega
      rw [he]
      exact break_case p x r hp hx hr (ws_induction white_case break_case r hr)
termination_by w => w.length

/-- What a line break leaves. -/
private theorem lineBreak?_break {x : Char} {s : List Char} (hx : breakChar x = true) :
    ∃ r, lineBreak? (x :: s) = some r ∧ (r = s ∨ (x = '\r' ∧ s = '\n' :: r)) := by
  rcases break_cases hx with rfl | rfl
  · exact ⟨s, rfl, .inl rfl⟩
  · match s with
    | '\n' :: r => exact ⟨r, rfl, .inr ⟨rfl, rfl⟩⟩
    | [] => exact ⟨[], rfl, .inl rfl⟩
    | c :: r =>
      by_cases hc : c = '\n'
      · subst hc
        exact ⟨r, rfl, .inr ⟨rfl, rfl⟩⟩
      · refine ⟨c :: r, ?_, .inl rfl⟩
        simp [lineBreak?, hc]

private theorem lineBreak?_token {y : Char} {s : List Char} (hy : breakChar y = false) :
    lineBreak? (y :: s) = none := by
  have h1 : y ≠ '\r' := by rintro rfl; cases hy
  have h2 : y ≠ '\n' := by rintro rfl; cases hy
  unfold lineBreak?
  split <;> simp_all

private theorem lineBreak?_some {d r : List Char} (h : lineBreak? d = some r) :
    d = '\r' :: '\n' :: r ∨ d = '\r' :: r ∨ d = '\n' :: r := by
  unfold lineBreak? at h
  split at h <;> simp_all

private theorem restOfLine?_token {sol : Bool} {p : List Char} {y : Char} {s : List Char} (hp : AllWhite p)
    (hy1 : white y = false) (hy2 : breakChar y = false) (hy3 : y ≠ '#') : restOfLine? sol (p ++ y :: s) = none := by
  unfold restOfLine?
  rw [List.dropWhile_append_of_pos hp, List.dropWhile_cons_of_neg (by simp [hy1])]
  split
  · rename_i u h
    cases h
    exact absurd rfl hy3
  · exact lineBreak?_token hy2

private theorem restOfLine?_break {sol : Bool} {p : List Char} {x : Char} {s : List Char} (hp : AllWhite p)
    (hx : breakChar x = true) : restOfLine? sol (p ++ x :: s) = lineBreak? (x :: s) := by
  have h1 : white x = false := by rcases break_cases hx with rfl | rfl <;> rfl
  have h2 : x ≠ '#' := by rintro rfl; cases hx
  unfold restOfLine?
  rw [List.dropWhile_append_of_pos hp, List.dropWhile_cons_of_neg (by simp [h1])]
  split
  · rename_i u h
    cases h
    exact absurd rfl h2
  · rfl

private theorem restOfLine?_white {sol : Bool} {p : List Char} (hp : AllWhite p) : restOfLine? sol p = some [] := by
  have h : p.dropWhile white = [] := by simpa using List.dropWhile_append_of_pos (l₂ := []) hp
  unfold restOfLine?
  rw [h]
  rfl

/-- After the rest of its first line, JSON's white space leaves white space. -/
private theorem restOfLine?_ws : ∀ (w : List Char), Rfc8259.Ws w → ∃ u, restOfLine? false w = some u ∧ Rfc8259.Ws u :=
  ws_induction (fun _ hp => ⟨[], restOfLine?_white hp, fun _ h => nomatch h⟩)
    (fun p x r hp hx hr _ => by
      obtain ⟨u, hu, hus⟩ := lineBreak?_break (s := r) hx
      refine ⟨u, by rw [restOfLine?_break hp hx, hu], ?_⟩
      rcases hus with rfl | ⟨-, rfl⟩
      · exact hr
      · exact ws_tail hr)

private theorem commentLines_nil : commentLines [] = [] := by
  rw [commentLines]

private theorem commentLines_of_rest {s r : List Char} (h : restOfLine? true s = some r) (hl : r.length < s.length) :
    commentLines s = commentLines r := by
  match s with
  | [] => simp at hl
  | c :: t =>
    rw [commentLines]
    split
    · rename_i r' h'
      rw [h] at h'
      cases h'
      rfl
    · rename_i h'
      rw [h] at h'
      cases h'

private theorem commentLines_of_none {s : List Char} (h : restOfLine? true s = none) : commentLines s = s := by
  match s with
  | [] => simp [restOfLine?, lineEnd?] at h
  | c :: t =>
    rw [commentLines]
    split
    · rename_i r' h'
      rw [h] at h'
      cases h'
    · rfl

private theorem commentLines_lf {p s : List Char} (hp : AllWhite p) :
    commentLines (p ++ '\n' :: s) = commentLines s :=
  commentLines_of_rest (by rw [restOfLine?_break hp rfl]; rfl) (by simp; omega)

private theorem commentLines_lf' {s : List Char} : commentLines ('\n' :: s) = commentLines s :=
  commentLines_lf (p := []) (fun _ h => nomatch h)

/-- A line of spaces and tabs, with its line break, is blank. -/
private theorem commentLines_break {p : List Char} {x : Char} {s : List Char} (hp : AllWhite p)
    (hx : breakChar x = true) : commentLines (p ++ x :: s) = commentLines s := by
  obtain ⟨r, hr, hrs⟩ := lineBreak?_break (s := s) hx
  have hl : r.length < (p ++ x :: s).length := by
    rcases hrs with rfl | ⟨-, rfl⟩ <;> simp <;> omega
  rw [commentLines_of_rest (by rw [restOfLine?_break hp hx, hr]) hl]
  rcases hrs with rfl | ⟨-, rfl⟩
  · rfl
  · exact commentLines_lf'.symm

/-- The blank lines of JSON's white space before a token go; the token's line stays. -/
private theorem commentLines_ws_token {y : Char} {s : List Char} (hy1 : white y = false) (hy2 : breakChar y = false)
    (hy3 : y ≠ '#') : ∀ (w : List Char), Rfc8259.Ws w → ∃ q, AllWhite q ∧ commentLines (w ++ y :: s) = q ++ y :: s :=
  ws_induction (fun p hp => ⟨p, hp, commentLines_of_none (restOfLine?_token hp hy1 hy2 hy3)⟩)
    (fun p x r hp hx _ ⟨q, hq, h⟩ =>
      ⟨q, hq, by rw [List.append_assoc, List.cons_append, commentLines_break hp hx, h]⟩)

/-- JSON's white space is blank lines. -/
private theorem commentLines_ws : ∀ (w : List Char), Rfc8259.Ws w → commentLines w = [] :=
  ws_induction
    (fun p hp => by
      match p, hp with
      | [], _ => exact commentLines_nil
      | x :: p, hp => rw [commentLines_of_rest (restOfLine?_white hp) (by simp), commentLines_nil])
    (fun p x r hp hx _ h => by rw [commentLines_break hp hx, h])

/-- JSON's white space before a token is a separation. -/
private theorem sep_ws_token {y : Char} {s : List Char} (hy1 : white y = false) (hy2 : breakChar y = false)
    (hy3 : y ≠ '#') : ∀ (w : List Char), Rfc8259.Ws w → sep 0 (w ++ y :: s) = y :: s :=
  ws_induction
    (fun p hp => by
      unfold sep separate?
      rw [restOfLine?_token hp hy1 hy2 hy3]
      match p, hp with
      | [], _ => simp [hy1]
      | x :: p, hp =>
        have hx : white x = true := hp x List.mem_cons_self
        simp only [List.cons_append, List.head?_cons, Option.any_some, hx, ite_true, Option.getD_some]
        rw [List.dropWhile_cons_of_pos hx,
          List.dropWhile_append_of_pos (fun c hc => hp c (List.mem_cons_of_mem _ hc)),
          List.dropWhile_cons_of_neg (by simp [hy1])])
    (fun p x r hp hx hr _ => by
      obtain ⟨u, hu, hus⟩ := lineBreak?_break (s := r ++ y :: s) hx
      have hc : commentLines u = commentLines (r ++ y :: s) := by
        rcases hus with rfl | ⟨-, h⟩
        · rfl
        · rw [h, commentLines_lf']
      obtain ⟨q, hq, hcl⟩ := commentLines_ws_token (s := s) hy1 hy2 hy3 r hr
      unfold sep separate?
      rw [List.append_assoc, List.cons_append, restOfLine?_break hp hx, hu]
      simp only [hc, hcl, linePrefix?]
      rw [ite_eq_left (by omega), List.dropWhile_append_of_pos hq, List.dropWhile_cons_of_neg (by simp [hy1])]
      rfl)

private theorem sep_ws_closer {y : Char} {w g : List Char} (hy : Closer y) (hw : Rfc8259.Ws w) :
    sep 0 (w ++ y :: g) = y :: g :=
  sep_ws_token (by rcases hy with rfl | rfl | rfl | rfl <;> rfl) (closer_break hy)
    (by rcases hy with rfl | rfl | rfl | rfl <;> decide) w hw

/-! ### Plain scalars -/

private theorem white_of_plainSafe {inFlow : Bool} {c : Char} (h : plainSafe inFlow c = true) : white c = false := by
  cases hw : white c
  · rfl
  · simp [plainSafe, nsChar, hw] at h

/-- The characters of a plain scalar after its first, none `:` or `#`. -/
private abbrev PlainChars (inFlow : Bool) (t : List Char) : Prop :=
  ∀ c ∈ t, plainSafe inFlow c = true ∧ c ≠ ':' ∧ c ≠ '#'

/-- A plain scalar takes such characters, then stops where `f` stops it. -/
private theorem plainRest_word {inFlow : Bool} {f : List Char} (hf : plainRest inFlow f = ([], f)) :
    ∀ (t : List Char), PlainChars inFlow t → plainRest inFlow (t ++ f) = (t, f)
  | [], _ => hf
  | c :: t, ht => by
    obtain ⟨h1, h2, h3⟩ := ht c List.mem_cons_self
    have hw := white_of_plainSafe h1
    have hd : (c :: t ++ f).dropWhile white = c :: (t ++ f) := List.dropWhile_cons_of_neg (by simp [hw])
    have hg : plainGoes inFlow (c :: t ++ f) c (t ++ f) = true := by simp [plainGoes, h1, h2, h3]
    rw [plainRest_cons hd, ite_eq_left hg, plainRest_word hf t (fun x hx => ht x (List.mem_cons_of_mem _ hx))]
    simp [hw]

private theorem plain?_word {inFlow : Bool} {c : Char} {t f : List Char}
    (hc : plainFirst inFlow (c :: (t ++ f)) = true) (ht : PlainChars inFlow t) (hf : plainRest inFlow f = ([], f)) :
    plain? inFlow ((c :: t) ++ f) = some (c :: t, f) := by
  simp only [List.cons_append, plain?, hc, ite_true, plainRest_word hf t ht]

/-- A plain scalar stops before JSON's white space and the end, or, in a flow collection, JSON's white space and a
separator or closing bracket. -/
private theorem plainRest_stop {inFlow : Bool} {g : List Char}
    (hg : g = [] ∨ ∃ y g', g = y :: g' ∧ inFlow = true ∧ (y = ',' ∨ y = ']' ∨ y = '}')) :
    ∀ (w : List Char), Rfc8259.Ws w → plainRest inFlow (w ++ g) = ([], w ++ g) :=
  ws_induction
    (fun p hp => by
      rcases hg with rfl | ⟨y, g', rfl, rfl, hy⟩
      · exact plainRest_nil (by simpa using List.dropWhile_append_of_pos (l₂ := []) hp)
      · have hd : (p ++ y :: g').dropWhile white = y :: g' := by
          rw [List.dropWhile_append_of_pos hp,
            List.dropWhile_cons_of_neg (by rcases hy with rfl | rfl | rfl <;> decide)]
        have hs : plainGoes true (p ++ y :: g') y g' = false := by rcases hy with rfl | rfl | rfl <;> rfl
        rw [plainRest_cons hd, hs]
        rfl)
    (fun p x r hp hx _ _ => by
      have h1 : white x = false := by rcases break_cases hx with rfl | rfl <;> rfl
      have hd : ((p ++ x :: r) ++ g).dropWhile white = x :: (r ++ g) := by
        rw [List.append_assoc, List.dropWhile_append_of_pos hp, List.cons_append,
          List.dropWhile_cons_of_neg (by simp [h1])]
      have hs : plainGoes inFlow ((p ++ x :: r) ++ g) x (r ++ g) = false := by
        rcases break_cases hx with rfl | rfl <;> cases inFlow <;> rfl
      rw [plainRest_cons hd, hs]
      rfl)

private theorem plainRest_ws {w : List Char} (hw : Rfc8259.Ws w) : plainRest false w = ([], w) := by
  simpa using plainRest_stop (inFlow := false) (g := []) (.inl rfl) w hw

private theorem plainRest_closer {y : Char} {w g : List Char} (hy : y = ',' ∨ y = ']' ∨ y = '}')
    (hw : Rfc8259.Ws w) : plainRest true (w ++ y :: g) = ([], w ++ y :: g) :=
  plainRest_stop (.inr ⟨y, g, rfl, rfl, hy⟩) w hw

/-- The characters of a JSON number. -/
private abbrev NumChar (x : Char) : Prop := x.isDigit = true ∨ x = '-' ∨ x = '+' ∨ x = '.' ∨ x = 'e' ∨ x = 'E'

private theorem numChar_plain {inFlow : Bool} {x : Char} (h : NumChar x) :
    plainSafe inFlow x = true ∧ x ≠ ':' ∧ x ≠ '#' := by
  rcases h with h | rfl | rfl | rfl | rfl | rfl
  · rcases digit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases inFlow <;> decide
  all_goals cases inFlow <;> decide

private theorem numChar_break {x : Char} (h : NumChar x) : breakChar x = false := by
  rcases h with h | rfl | rfl | rfl | rfl | rfl
  · rcases digit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals decide

private theorem digits_cons {ds : List Char} (h : Rfc8259.Digits ds) : ∃ d r, ds = d :: r ∧ d.isDigit = true := by
  obtain ⟨hne, hd⟩ := h
  match ds, hne with
  | d :: r, _ => exact ⟨d, r, rfl, hd d List.mem_cons_self⟩

/-- A JSON number starts with a digit, or with a minus sign and a digit. -/
private theorem number_head {b : List Char} {v : Value} (h : Rfc8259.Number b v) :
    ∃ c t, b = c :: t ∧ (c.isDigit = true ∨ (c = '-' ∧ ∃ d t', t = d :: t' ∧ d.isDigit = true)) := by
  obtain ⟨negative, whole, fr, e, fraction, exponent, rfl, hw, -, -, -⟩ := h
  obtain ⟨d, r, rfl, hd⟩ := digits_cons hw.1
  cases negative
  · exact ⟨d, r ++ fr ++ e, by simp, .inl hd⟩
  · exact ⟨'-', d :: r ++ fr ++ e, by simp, .inr ⟨rfl, d, r ++ fr ++ e, by simp, hd⟩⟩

private theorem number_chars {b : List Char} {v : Value} (h : Rfc8259.Number b v) : ∀ x ∈ b, NumChar x := by
  obtain ⟨negative, whole, fr, e, fraction, exponent, rfl, hw, hf, he, -⟩ := h
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · cases negative
    · simp at hx
    · simp only [ite_true, List.mem_singleton] at hx
      exact .inr (.inl hx)
  · exact .inl (hw.1.2 x hx)
  · cases hf with
    | none => simp at hx
    | some hds =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inl (hds.2 x hx)
  · cases he with
    | none => simp at hx
    | plain he hds =>
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases he with rfl | rfl <;> simp [NumChar]
      · exact .inl (hds.2 x hx)
    | plus he hds =>
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases he with rfl | rfl <;> simp [NumChar]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [NumChar]
      · exact .inl (hds.2 x hx)
    | minus he hds =>
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases he with rfl | rfl <;> simp [NumChar]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [NumChar]
      · exact .inl (hds.2 x hx)

/-- A JSON number is a plain scalar, before what stops one. -/
private theorem plain?_number {inFlow : Bool} {b f : List Char} {v : Value} (h : Rfc8259.Number b v)
    (hf : plainRest inFlow f = ([], f)) : plain? inFlow (b ++ f) = some (b, f) := by
  obtain ⟨c, t, rfl, hc⟩ := number_head h
  have hchars := number_chars h
  have ht : PlainChars inFlow t := fun x hx => numChar_plain (hchars x (List.mem_cons_of_mem _ hx))
  refine plain?_word ?_ ht hf
  rcases hc with hc | ⟨rfl, d, t', rfl, hd⟩
  · rcases digit_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have := (numChar_plain (inFlow := inFlow) (.inl hd)).1
    simp [plainFirst, this]

/-! ### The core schema on a JSON number -/

private theorem sign_digit {d : Char} {r : List Char} (hd : d.isDigit = true) : sign (d :: r) = (false, d :: r) := by
  rcases digit_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem takeWhile_digits {ds r : List Char} (hds : ∀ c ∈ ds, c.isDigit = true)
    (hr : ∀ c t, r = c :: t → c.isDigit = false) : (ds ++ r).takeWhile Char.isDigit = ds := by
  rw [List.takeWhile_append_of_pos hds]
  match r, hr with
  | [], _ => simp
  | c :: t, hr => simp [hr c t rfl]

/-- An exponent starts with `e` or `E`. -/
private theorem exponent_head {e : List Char} {exponent : Option Int} (h : Rfc8259.Exponent e exponent) :
    ∀ c t, e = c :: t → c = 'e' ∨ c = 'E' := by
  intro c t he
  cases h with
  | none => cases he
  | plain h _ | plus h _ | minus h _ => cases he; exact h

private theorem exponent?_of {e : List Char} {exponent : Option Int} (h : Rfc8259.Exponent e exponent) :
    exponent? e = some exponent := by
  cases h with
  | none => rfl
  | plain he hds =>
    obtain ⟨d, r, rfl, hd⟩ := digits_cons hds
    have hall : (d :: r).all Char.isDigit = true := List.all_eq_true.mpr hds.2
    rcases he with rfl | rfl <;> simp [exponent?, sign_digit hd, hall]
  | plus he hds =>
    have hall : _ := List.all_eq_true.mpr hds.2
    obtain ⟨d, r, rfl, -⟩ := digits_cons hds
    rcases he with rfl | rfl <;> simp [exponent?, sign, hall]
  | minus he hds =>
    have hall : _ := List.all_eq_true.mpr hds.2
    obtain ⟨d, r, rfl, -⟩ := digits_cons hds
    rcases he with rfl | rfl <;> simp [exponent?, sign, hall]

/-- A number in base 10 of the core schema has the value that JSON gives it. -/
private theorem decimal?_number {negative : Bool} {whole fr e : List Char} {fraction : Option (List Char)}
    {exponent : Option Int} (hw : Rfc8259.Whole whole) (hf : Rfc8259.Fraction fr fraction)
    (he : Rfc8259.Exponent e exponent) :
    decimal? ((if negative then ['-'] else []) ++ whole ++ fr ++ e) =
      some (Rfc8259.numberOf negative whole fraction exponent) := by
  obtain ⟨d, r, rfl, hd⟩ := digits_cons hw.1
  have hs : sign ((if negative then ['-'] else []) ++ d :: r ++ fr ++ e) = (negative, d :: r ++ fr ++ e) := by
    cases negative
    · simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append]
      exact sign_digit hd
    · rfl
  have hfe : ∀ c t, fr ++ e = c :: t → c.isDigit = false := by
    intro c t h
    cases hf with
    | none => rcases exponent_head he c t h with rfl | rfl <;> rfl
    | some _ => cases h; rfl
  have htw : (d :: r ++ fr ++ e).takeWhile Char.isDigit = d :: r := by
    rw [List.append_assoc]
    exact takeWhile_digits hw.1.2 hfe
  have hdrop : (d :: r ++ fr ++ e).drop (d :: r).length = fr ++ e := by
    rw [List.append_assoc, List.drop_left]
  unfold decimal?
  simp only [hs, htw, hdrop]
  cases hf with
  | none =>
    simp only [List.nil_append]
    split
    · next _ t =>
      rcases exponent_head he '.' t rfl with h | h <;> exact absurd h (by decide)
    · simp [exponent?_of he]
  | some hds =>
    have hds' : (_ ++ e).takeWhile Char.isDigit = _ := takeWhile_digits hds.2 (fun c t h => by
      rcases exponent_head he c t h with rfl | rfl <;> rfl)
    simp [hds', exponent?_of he]

private theorem based?_none {c : Char} {t : List Char} (h : c ≠ '0') : based? (c :: t) = none := by
  unfold based?
  split <;> simp_all

private theorem based?_zero {t : List Char} (h1 : t.head? ≠ some 'o') (h2 : t.head? ≠ some 'x') :
    based? ('0' :: t) = none := by
  unfold based?
  split <;> simp_all

/-- The first character of a JSON number starts no null or boolean, and is no point. -/
private theorem numHead_ne {y : Char} (h : y = '-' ∨ y.isDigit = true) :
    y ≠ '~' ∧ y ≠ 'n' ∧ y ≠ 'N' ∧ y ≠ 't' ∧ y ≠ 'T' ∧ y ≠ 'f' ∧ y ≠ 'F' ∧ y ≠ '.' := by
  rcases h with rfl | h
  · decide
  · rcases digit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem resolve_digits {y : Char} {t : List Char} (hy : y = '-' ∨ y.isDigit = true)
    (hs : special (y :: t) = false) (hb : based? (y :: t) = none) :
    resolve (y :: t) = some ((decimal? (y :: t)).getD (.string (String.ofList (y :: t)))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := numHead_ne hy
  simp [resolve, h1, h2, h3, h4, h5, h6, h7, hs, hb]

/-- The core schema resolves a JSON number to the value it holds as JSON. -/
private theorem resolve_number {b : List Char} {v : Value} (h : Rfc8259.Number b v) : resolve b = some v := by
  obtain ⟨negative, whole, fr, e, fraction, exponent, rfl, hw, hf, he, rfl⟩ := h
  have hdec := decimal?_number (negative := negative) hw hf he
  obtain ⟨d, r, rfl, hd⟩ := digits_cons hw.1
  have hdot := (numHead_ne (.inr hd)).2.2.2.2.2.2.2
  have hfe : (fr ++ e).head? ≠ some 'o' ∧ (fr ++ e).head? ≠ some 'x' := by
    cases hf with
    | none =>
      cases he with
      | none => simp
      | plain h _ | plus h _ | minus h _ => rcases h with rfl | rfl <;> simp
    | some _ => simp
  cases negative
  · simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append] at hdec ⊢
    have hb : based? (d :: (r ++ fr ++ e)) = none := by
      by_cases h0 : d = '0'
      · subst h0
        have hr : r = [] := by simpa using hw.2 rfl
        subst hr
        exact based?_zero (by simpa using hfe.1) (by simpa using hfe.2)
      · exact based?_none h0
    have hs : special (d :: (r ++ fr ++ e)) = false := by
      simp [special, sign_digit hd, hdot]
    rw [resolve_digits (.inr hd) hs hb, hdec]
    rfl
  · simp only [ite_true, List.cons_append, List.nil_append] at hdec ⊢
    have hs : special ('-' :: d :: (r ++ fr ++ e)) = false := by
      simp [special, sign, hdot]
    rw [resolve_digits (.inl rfl) hs (based?_none (by decide)), hdec]
    rfl

/-! ### Double-quoted scalars -/

private theorem unescape_ne {e c : Char} (h : Rfc8259.unescape? e = some c) : e ≠ 'x' ∧ e ≠ 'u' ∧ e ≠ 'U' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases h

private theorem escape_of_unescape {e c : Char} (h : Rfc8259.unescape? e = some c) : escape? e = some c := by
  unfold Rfc8259.unescape? at h
  split at h <;> first | (cases h; rfl) | cases h

/-- A double-quoted scalar reads the characters of a JSON string as JSON does. -/
private theorem doubleQuoted?_chars {f : List Char} : ∀ {t held : List Char}, Rfc8259.Chars t held →
    doubleQuoted? (t ++ '"' :: f) = some (held, f)
  | _, _, .nil => rfl
  | _, _, @Rfc8259.Chars.plain c _ _ h1 h2 h3 rest => by
    rw [List.cons_append, doubleQuoted?.eq_6 _ _ h2 (fun _ _ _ h => absurd h h3) (fun _ _ _ _ _ h => absurd h h3)
      (fun _ _ _ _ _ _ _ _ _ h => absurd h h3) (fun _ _ h => absurd h h3), doubleQuoted?_chars rest]
    have : jsonChar c = true := by simp [jsonChar]; omega
    simp [this, h3, consText]
  | _, _, .escape he rest => by
    obtain ⟨h1, h2, h3⟩ := unescape_ne he
    rw [List.cons_append, List.cons_append, doubleQuoted?.eq_5 _ _ (fun _ _ _ h => absurd h h1)
      (fun _ _ _ _ _ h => absurd h h2) (fun _ _ _ _ _ _ _ _ _ h => absurd h h3), escape_of_unescape he,
      doubleQuoted?_chars rest]
    rfl
  | _, _, .unicode hx hr rest => by
    simp only [List.cons_append]
    rw [doubleQuoted?.eq_3, hx]
    simp only
    rw [ite_eq_left hr, doubleQuoted?_chars rest]
    rfl
  | _, _, .surrogates hx h1 h2 hy h3 h4 rest => by
    simp only [List.cons_append]
    rw [doubleQuoted?.eq_3, hx]
    simp only
    rw [ite_eq_right (by omega), ite_eq_left h2]
    rw [hy]
    simp only
    rw [ite_eq_left ⟨h3, h4⟩, doubleQuoted?_chars rest]
    rfl

/-- A JSON string is a double-quoted scalar of the string it holds. -/
private theorem quoted?_str {k rest : List Char} {key : String} (h : Rfc8259.Str k key) :
    ∃ t, quoted? (k ++ rest) = some (t, rest) ∧ key = String.ofList t := by
  obtain ⟨t, held, rfl, hc, rfl⟩ := h
  refine ⟨held, ?_, rfl⟩
  simp only [List.cons_append, List.append_assoc]
  exact doubleQuoted?_chars hc

/-! ### How a JSON value starts -/

/-- How a JSON value starts: not with white space, a line break, a comment, a point or a byte order mark, nor with
two minus signs, so that no marker starts there. -/
private def Lead (t : List Char) : Prop :=
  ∃ y r, t = y :: r ∧ white y = false ∧ breakChar y = false ∧ y ≠ '#' ∧ y ≠ '.' ∧ y ≠ '\uFEFF' ∧
    (y = '-' → ∃ z r', r = z :: r' ∧ z ≠ '-')

private theorem Lead.append {t : List Char} (u : List Char) (h : Lead t) : Lead (t ++ u) := by
  obtain ⟨y, r, rfl, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨y, r ++ u, rfl, h1, h2, h3, h4, h5, fun hy => ?_⟩
  obtain ⟨z, r', rfl, hz⟩ := h6 hy
  exact ⟨z, r' ++ u, rfl, hz⟩

private theorem marker_lead {t : List Char} (h : Lead t) (f : List Char) : marker (t ++ f) = false := by
  obtain ⟨y, r, rfl, -, -, -, h4, -, h6⟩ := h
  by_cases hy : y = '-'
  · obtain ⟨z, r', rfl, hz⟩ := h6 hy
    subst hy
    exact marker_dash hz
  · exact marker_cons hy h4

private theorem sep_ws_lead {w t : List Char} (hw : Rfc8259.Ws w) (ht : Lead t) : sep 0 (w ++ t) = t := by
  obtain ⟨y, r, rfl, h1, h2, h3, -⟩ := ht
  exact sep_ws_token h1 h2 h3 w hw

private theorem lead_cons {y : Char} {r : List Char}
    (h : y = '"' ∨ y = '[' ∨ y = '{' ∨ y = 'n' ∨ y = 't' ∨ y = 'f' ∨ y.isDigit = true) : Lead (y :: r) := by
  refine ⟨y, r, rfl, ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | h
  any_goals exact ⟨rfl, rfl, by decide, by decide, by decide, fun h => absurd h (by decide)⟩
  rcases digit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by decide, by decide, by decide, fun h => absurd h (by decide)⟩

private theorem lead_number {b : List Char} {v : Value} (h : Rfc8259.Number b v) : Lead b := by
  obtain ⟨c, t, rfl, hc⟩ := number_head h
  rcases hc with hc | ⟨rfl, d, t', rfl, hd⟩
  · exact lead_cons (.inr (.inr (.inr (.inr (.inr (.inr hc))))))
  · refine ⟨'-', d :: t', rfl, rfl, rfl, by decide, by decide, by decide, fun _ => ⟨d, t', rfl, ?_⟩⟩
    rintro rfl
    cases hd

private theorem lead_str {k : List Char} {key : String} (h : Rfc8259.Str k key) : Lead k := by
  obtain ⟨t, held, rfl, -, -⟩ := h
  exact lead_cons (.inl rfl)

private theorem lead_of_val {b : List Char} {v : Value} : Rfc8259.Val b v → Lead b
  | .null => lead_cons (by decide)
  | .true => lead_cons (by decide)
  | .false => lead_cons (by decide)
  | .number h => lead_number h
  | .string h => lead_str h
  | .emptyArray _ | .array _ _ _ => lead_cons (.inr (.inl rfl))
  | .emptyTable _ | .table _ _ _ _ _ => lead_cons (.inr (.inr (.inl rfl)))

private theorem lead_of_elements {cs : List Char} {vs : List Value} : Rfc8259.Elements cs vs → Lead cs
  | .last h => lead_of_val h
  | .cons h _ _ _ => by
    simp only [List.append_assoc]
    exact (lead_of_val h).append _

private theorem lead_of_members {cs : List Char} {ms : List (String × Value)} : Rfc8259.Members cs ms → Lead cs
  | .last h _ _ _ => by
    simp only [List.append_assoc]
    exact (lead_str h).append _
  | .cons h _ _ _ _ _ _ => by
    simp only [List.append_assoc]
    exact (lead_str h).append _

/-! ### No marker after a line break -/

/-- After each line break, no marker starts, whatever follows. -/
private def Inner : List Char → Prop
  | [] => True
  | x :: r => (breakChar x = true → ∀ f, marker (r ++ f) = false) ∧ Inner r

private theorem inner_nil : Inner [] := trivial

private theorem inner_cons_iff {x : Char} {r : List Char} :
    Inner (x :: r) ↔ (breakChar x = true → ∀ f, marker (r ++ f) = false) ∧ Inner r := Iff.rfl

private theorem inner_cons {x : Char} {r : List Char} (hx : breakChar x = false) (h : Inner r) : Inner (x :: r) :=
  inner_cons_iff.mpr ⟨fun h' => absurd (hx ▸ h') (by decide), h⟩

private theorem inner_append {v : List Char} (hv : Inner v) : ∀ {u : List Char}, Inner u → Inner (u ++ v)
  | [], _ => hv
  | _ :: u, h => by
    rw [List.cons_append, inner_cons_iff]
    rw [inner_cons_iff] at h
    refine ⟨fun hx f => ?_, inner_append hv h.2⟩
    rw [List.append_assoc]
    exact h.1 hx _

private theorem inner_noBreak : ∀ {u : List Char}, (∀ x ∈ u, breakChar x = false) → Inner u
  | [], _ => inner_nil
  | x :: _, h => inner_cons (h x List.mem_cons_self) (inner_noBreak fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- JSON's white space before what starts no marker. -/
private theorem inner_ws {v : List Char} (hv : ∀ f, marker (v ++ f) = false) (hi : Inner v) :
    ∀ {w : List Char}, Rfc8259.Ws w → Inner (w ++ v)
  | [], _ => hi
  | _ :: w, h => by
    rw [List.cons_append, inner_cons_iff]
    refine ⟨fun _ f => ?_, inner_ws hv hi (ws_tail h)⟩
    match w, h with
    | [], _ => exact hv f
    | y :: _, h => exact marker_ws (h y (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem inner_ws_lead {v w : List Char} (hv : Lead v) (hi : Inner v) (hw : Rfc8259.Ws w) :
    Inner (w ++ v) :=
  inner_ws (marker_lead hv) hi hw

private theorem inner_ws_closer {y : Char} {v w : List Char} (hy : Closer y) (hi : Inner v) (hw : Rfc8259.Ws w) :
    Inner (w ++ y :: v) :=
  inner_ws (fun _ => marker_closer hy) (inner_cons (closer_break hy) hi) hw

private theorem hexValue_break {x : Char} (h : (Rfc8259.hexValue? x).isSome = true) : breakChar x = false := by
  cases hb : breakChar x
  · rfl
  · rcases break_cases hb with rfl | rfl <;> cases h

private theorem hex4?_break {a b c d : Char} {u : Nat} (h : Rfc8259.hex4? a b c d = some u) :
    breakChar a = false ∧ breakChar b = false ∧ breakChar c = false ∧ breakChar d = false := by
  unfold Rfc8259.hex4? at h
  cases ha : Rfc8259.hexValue? a <;> cases hb : Rfc8259.hexValue? b <;> cases hc : Rfc8259.hexValue? c <;>
    cases hd : Rfc8259.hexValue? d <;> simp only [ha, hb, hc, hd, bind, Option.bind, reduceCtorEq] at h
  exact ⟨hexValue_break (by simp [ha]), hexValue_break (by simp [hb]), hexValue_break (by simp [hc]),
    hexValue_break (by simp [hd])⟩

private theorem unescape_break {e c : Char} (h : Rfc8259.unescape? e = some c) : breakChar e = false := by
  unfold Rfc8259.unescape? at h
  split at h <;> first | rfl | cases h

/-- A JSON string has no line break. -/
private theorem chars_noBreak : ∀ {t held : List Char}, Rfc8259.Chars t held → ∀ x ∈ t, breakChar x = false
  | _, _, .nil, _, hx => nomatch hx
  | _, _, @Rfc8259.Chars.plain c _ _ h _ _ rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hb : breakChar x
      · rfl
      · rcases break_cases hb with rfl | rfl <;> simp at h
    · exact chars_noBreak rest x hx
  | _, _, .escape he rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact unescape_break he
    · exact chars_noBreak rest x hx
  | _, _, .unicode h _ rest, x, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hex4?_break h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
    any_goals first | rfl | assumption
    exact chars_noBreak rest x hx
  | _, _, .surrogates h _ _ h' _ _ rest, x, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hex4?_break h
    obtain ⟨h5, h6, h7, h8⟩ := hex4?_break h'
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
    any_goals first | rfl | assumption
    exact chars_noBreak rest x hx

private theorem inner_str {k : List Char} {key : String} (h : Rfc8259.Str k key) : Inner k := by
  obtain ⟨t, held, rfl, hc, -⟩ := h
  refine inner_noBreak fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact chars_noBreak hc x hx
  · rw [List.mem_singleton.mp hx]
    rfl

mutual

/-- In a JSON value, a line break comes only in white space, before a token. -/
private theorem inner_of_val : ∀ {b : List Char} {v : Value}, Rfc8259.Val b v → Inner b
  | _, _, .null | _, _, .true | _, _, .false => inner_noBreak (by decide)
  | _, _, .number h => inner_noBreak fun x hx => numChar_break (number_chars h x hx)
  | _, _, .string h => inner_str h
  | _, _, .emptyArray hw => by
    rw [List.cons_append]
    exact inner_cons rfl (inner_ws_closer (.inl rfl) inner_nil hw)
  | _, _, .array ha he hb => by
    simp only [List.cons_append, List.append_assoc]
    exact inner_cons rfl (inner_ws_lead ((lead_of_elements he).append _)
      (inner_append (inner_ws_closer (.inl rfl) inner_nil hb) (inner_of_elements he)) ha)
  | _, _, .emptyTable hw => by
    rw [List.cons_append]
    exact inner_cons rfl (inner_ws_closer (.inr (.inl rfl)) inner_nil hw)
  | _, _, .table ha hm hb _ _ => by
    simp only [List.cons_append, List.append_assoc]
    exact inner_cons rfl (inner_ws_lead ((lead_of_members hm).append _)
      (inner_append (inner_ws_closer (.inr (.inl rfl)) inner_nil hb) (inner_of_members hm)) ha)

private theorem inner_of_elements : ∀ {cs : List Char} {vs : List Value}, Rfc8259.Elements cs vs → Inner cs
  | _, _, .last h => inner_of_val h
  | _, _, .cons hv ha hb hr => by
    simp only [List.append_assoc, List.cons_append]
    exact inner_append (inner_ws_closer (.inr (.inr (.inl rfl)))
      (inner_ws_lead (lead_of_elements hr) (inner_of_elements hr) hb) ha) (inner_of_val hv)

private theorem inner_of_members : ∀ {cs : List Char} {ms : List (String × Value)}, Rfc8259.Members cs ms →
    Inner cs
  | _, _, .last hk ha hb hv => by
    simp only [List.append_assoc, List.cons_append]
    exact inner_append (inner_ws_closer (.inr (.inr (.inr rfl)))
      (inner_ws_lead (lead_of_val hv) (inner_of_val hv) hb) ha) (inner_str hk)
  | _, _, .cons hk ha hb hv hc hd hr => by
    simp only [List.append_assoc, List.cons_append]
    exact inner_append (inner_ws_closer (.inr (.inr (.inr rfl)))
      (inner_ws_lead ((lead_of_val hv).append _) (inner_append
        (inner_ws_closer (.inr (.inr (.inl rfl))) (inner_ws_lead (lead_of_members hr) (inner_of_members hr) hd) hc)
        (inner_of_val hv)) hb) ha)
      (inner_str hk)

end

/-- After each line break, no marker starts. -/
private def Clean : List Char → Prop
  | [] => True
  | x :: r => (breakChar x = true → marker r = false) ∧ Clean r

private theorem clean_cons_iff {x : Char} {r : List Char} :
    Clean (x :: r) ↔ (breakChar x = true → marker r = false) ∧ Clean r := Iff.rfl

private theorem clean_white {s : List Char} (h : Clean s) : ∀ {p : List Char}, AllWhite p → Clean (p ++ s)
  | [], _ => h
  | x :: _, hp => by
    rw [List.cons_append, clean_cons_iff]
    refine ⟨fun hx => ?_, clean_white h fun y hy => hp y (List.mem_cons_of_mem _ hy)⟩
    rcases white_cases (hp x List.mem_cons_self) with rfl | rfl <;> cases hx

private theorem clean_inner {c : List Char} (hc : Clean c) : ∀ {b : List Char}, Inner b → Clean (b ++ c)
  | [], _ => hc
  | _ :: _, h => by
    rw [List.cons_append, clean_cons_iff]
    rw [inner_cons_iff] at h
    exact ⟨fun hx => h.1 hx _, clean_inner hc h.2⟩

private theorem clean_ws : ∀ {c : List Char}, Rfc8259.Ws c → Clean c
  | [], _ => trivial
  | _ :: c, h => by
    rw [clean_cons_iff]
    refine ⟨fun _ => ?_, clean_ws (ws_tail h)⟩
    match c, h with
    | [], _ => rfl
    | y :: _, h => exact marker_ws (h y (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem clean_drop {s : List Char} : ∀ {p : List Char}, Clean (p ++ s) → Clean s
  | [], h => h
  | _ :: _, h => clean_drop (clean_cons_iff.mp h).2

/-- A text in which no line after the first starts with a marker is one document. -/
private theorem splitDocument_clean (s : List Char) (h : Clean s) : splitDocument s = (s, []) := by
  cases hl : line s with
  | mk l o =>
    cases o with
    | none => exact splitDocument_none hl
    | some r =>
      have hlen := line_length hl
      rw [splitDocument_some hl]
      have hs := List.takeWhile_append_dropWhile (p := (!breakChar ·)) (l := s)
      simp only [line, Prod.mk.injEq] at hl
      obtain ⟨-, hd⟩ := hl
      have hc : Clean (s.dropWhile (!breakChar ·)) :=
        clean_drop (p := s.takeWhile (!breakChar ·)) (by rw [hs]; exact h)
      obtain ⟨q, hq, hm, hr⟩ : ∃ q, s = q ++ r ∧ marker r = false ∧ Clean r := by
        rcases lineBreak?_some hd with he | he | he <;> rw [he] at hc hs
        · exact ⟨s.takeWhile (!breakChar ·) ++ ['\r', '\n'], by rw [List.append_assoc]; exact hs.symm,
            (clean_cons_iff.mp (clean_cons_iff.mp hc).2).1 rfl, (clean_cons_iff.mp (clean_cons_iff.mp hc).2).2⟩
        · exact ⟨s.takeWhile (!breakChar ·) ++ ['\r'], by rw [List.append_assoc]; exact hs.symm,
            (clean_cons_iff.mp hc).1 rfl, (clean_cons_iff.mp hc).2⟩
        · exact ⟨s.takeWhile (!breakChar ·) ++ ['\n'], by rw [List.append_assoc]; exact hs.symm,
            (clean_cons_iff.mp hc).1 rfl, (clean_cons_iff.mp hc).2⟩
      rw [hm, splitDocument_clean r hr]
      subst hq
      simp
termination_by s.length

/-! ### Flow nodes -/

mutual

/-- A JSON value is a flow node of the same value at indentation 0, before what stops a plain scalar. -/
private theorem flow_of_val : ∀ {b : List Char} {v : Value}, Rfc8259.Val b v →
    ∀ (inFlow : Bool) (f : List Char), plainRest inFlow f = ([], f) → FlowNode 0 inFlow (b ++ f) v f
  | _, _, .null, inFlow, _, hf => .plain (plain?_word rfl (by cases inFlow <;> decide) hf) rfl
  | _, _, .true, inFlow, _, hf => .plain (plain?_word rfl (by cases inFlow <;> decide) hf) rfl
  | _, _, .false, inFlow, _, hf => .plain (plain?_word rfl (by cases inFlow <;> decide) hf) rfl
  | _, _, .number h, _, _, hf => .plain (plain?_number h hf) (resolve_number h)
  | _, _, .string h, _, f, _ => by
    obtain ⟨t, hq, rfl⟩ := quoted?_str (rest := f) h
    exact .quoted hq
  | _, _, .emptyArray hw, _, _, _ => by
    simp only [List.cons_append, List.append_assoc]
    exact .emptySequence (sep_ws_closer (.inl rfl) hw)
  | _, _, .array ha he hb, _, f, _ => by
    simp only [List.cons_append, List.append_assoc]
    refine .sequence ?_
    rw [sep_ws_lead ha ((lead_of_elements he).append _)]
    exact entries_of_elements he _ f hb
  | _, _, .emptyTable hw, _, _, _ => by
    simp only [List.cons_append, List.append_assoc]
    exact .emptyMapping (sep_ws_closer (.inr (.inl rfl)) hw)
  | _, _, .table ha hm hb hp hs, _, f, _ => by
    simp only [List.cons_append, List.append_assoc]
    refine .mapping ?_ hp hs
    rw [sep_ws_lead ha ((lead_of_members hm).append _)]
    exact pairs_of_members hm _ f hb

/-- The elements of a JSON array are the entries of a flow sequence, before its `]`. -/
private theorem entries_of_elements : ∀ {cs : List Char} {vs : List Value}, Rfc8259.Elements cs vs →
    ∀ (w f : List Char), Rfc8259.Ws w → FlowEntries 0 (cs ++ (w ++ ']' :: f)) vs f
  | _, _, .last h, w, _, hw =>
    .last (flow_of_val h true _ (plainRest_closer (.inr (.inl rfl)) hw)) (sep_ws_closer (.inl rfl) hw)
  | _, _, .cons hv ha hb hr, w, f, hw => by
    simp only [List.append_assoc, List.cons_append]
    refine .cons (flow_of_val hv true _ (plainRest_closer (.inl rfl) ha))
      (sep_ws_closer (.inr (.inr (.inl rfl))) ha) ?_
    rw [sep_ws_lead hb ((lead_of_elements hr).append _)]
    exact entries_of_elements hr w f hw

/-- The members of a JSON object are the entries of a flow mapping, before its `}`. -/
private theorem pairs_of_members : ∀ {cs : List Char} {ms : List (String × Value)}, Rfc8259.Members cs ms →
    ∀ (w f : List Char), Rfc8259.Ws w → FlowPairs 0 (cs ++ (w ++ '}' :: f)) ms f
  | _, _, .last hk ha hb hv, w, f, hw => by
    simp only [List.append_assoc, List.cons_append]
    obtain ⟨t, hq, rfl⟩ := quoted?_str (rest := _) hk
    refine .last (.quoted hq (sep_ws_closer (.inr (.inr (.inr rfl))) ha) ?_)
      (sep_ws_closer (.inr (.inl rfl)) hw)
    rw [sep_ws_lead hb ((lead_of_val hv).append _)]
    exact flow_of_val hv true _ (plainRest_closer (.inr (.inr rfl)) hw)
  | _, _, @Rfc8259.Members.cons _ _ _ _ _ d rest _ _ _ hk ha hb hv hc hd hr, w, f, hw => by
    simp only [List.append_assoc, List.cons_append]
    obtain ⟨t, hq, rfl⟩ := quoted?_str (rest := _) hk
    refine .cons (.quoted hq (sep_ws_closer (.inr (.inr (.inr rfl))) ha) ?_)
      (sep_ws_closer (g := d ++ (rest ++ (w ++ '}' :: f))) (.inr (.inr (.inl rfl))) hc) ?_
    · rw [sep_ws_lead hb ((lead_of_val hv).append _)]
      exact flow_of_val hv true _ (plainRest_closer (.inl rfl) hc)
    · rw [sep_ws_lead hd ((lead_of_members hr).append _)]
      exact pairs_of_members hr w f hw

end

/-! ### Texts -/

/-- A JSON text is a YAML text that holds the same value: after the blank lines of the white space before it, its
value is a flow node at the top. -/
theorem text_of_strict {cs : List Char} {v : Value} (h : Rfc8259.Strict cs v) : Text cs v := by
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := h
  obtain ⟨y, r, hbr, hy1, hy2, hy3, -, hy5, -⟩ := lead_of_val hb
  unfold Text
  split
  · rename_i t heq
    exfalso
    match a, ha, heq with
    | [], _, heq =>
      rw [List.nil_append, hbr, List.cons_append] at heq
      exact hy5 (List.cons.inj heq).1
    | x :: _, ha, heq =>
      have hx := ha x List.mem_cons_self
      rw [List.append_assoc, List.cons_append] at heq
      rw [(List.cons.inj heq).1] at hx
      rcases hx with h | h | h | h <;> exact absurd h (by decide)
  · obtain ⟨q, hq, hcl⟩ := commentLines_ws_token (s := r ++ c) hy1 hy2 hy3 a ha
    rw [List.append_assoc, hbr, List.cons_append, hcl]
    have hclean : Clean (q ++ y :: (r ++ c)) := by
      refine clean_white ?_ hq
      rw [← List.cons_append, ← hbr]
      exact clean_inner (clean_ws hc) (inner_of_val hb)
    rw [splitDocument_clean _ hclean]
    obtain ⟨w, hw, hww⟩ := restOfLine?_ws c hc
    have hnode : FlowNode 0 false (y :: (r ++ c)) v c := by
      rw [← List.cons_append, ← hbr]
      exact flow_of_val hb false c (plainRest_ws hc)
    have hprefix : linePrefix? (-1 + 1) (q ++ y :: (r ++ c)) = some (y :: (r ++ c)) := by
      simp only [linePrefix?]
      rw [ite_eq_left (by omega), List.dropWhile_append_of_pos hq, List.dropWhile_cons_of_neg (by simp [hy1])]
    have hmarker : marker (q ++ y :: (r ++ c)) = false := by
      match q, hq with
      | [], _ =>
        rw [List.nil_append, ← List.cons_append, ← hbr]
        exact marker_lead (lead_of_val hb) c
      | z :: _, hq =>
        rcases white_cases (hq z List.mem_cons_self) with h | h <;> exact marker_ws (by simp [h])
    refine ⟨.bare (by simp) hmarker (.flow hprefix hnode hw) ?_, ?_⟩
    · rw [commentLines_ws w hww, commentLines_nil]
    · exact .done

/-- Every text that ExactJSON reads as JSON is a YAML text that holds the same value. -/
theorem holds_of_json {b : ByteArray} {v : Value} (h : ExactJSON.Holds b v) : Holds b v := by
  obtain ⟨s, hs, ht⟩ := h
  exact ⟨s, hs, text_of_strict (Rfc8259.text_iff_strict.mp ht)⟩

/-- The reader reads every text that ExactJSON reads, as the same value. -/
theorem read_json (maxDepth : Nat) (b : ByteArray) (v : Value) (h : Value.read maxDepth b = .ok v) :
    read maxDepth b = .ok v :=
  have hj := (ExactJSON.read_text maxDepth b v).mp h
  (read_text maxDepth b v).mpr ⟨holds_of_json hj.1, hj.2⟩

/-- read_json rejects a reader that refuses everything, the JSON text `1` among it. -/
theorem read_json_rejects_failure : kill% read_json (read := fun _ _ => .error ⟨0, ""⟩) := by
  intro h
  nomatch h 0 ⟨#[49]⟩ (.integer 1) (ExactJSON.read_one 0)

end ExactJSON.YAML
