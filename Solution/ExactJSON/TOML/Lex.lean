module

public import ExactJSON.TOML.Grammar
public import Solution.ExactJSON.TextReader
public import ExactJSON.CalendarLaws

/-!
The lexical functions that the reader runs, over the positions of a text (`ExactJSON.TextReader`). Each reads, from a
position, what a function of `ExactTOML.Grammar` reads from the rest of the text there, and gives the position after it:
mapped to rests, it is that function (`stringAt?_rest`, `scalarAt?_rest`, and the like). Each runs in time linear in
what it reads, or about so for the digits of a number, without deep recursion, and builds only what it gives: a string
or a key as a `String`, and a number's value from its digits, pushed one at a time in a `DigitAcc` (`decimalAt?_rest`,
`baseValue_acc`); of a fraction of a second, only the nine digits that count (`nanoseconds_take`). Then what the
grammar's functions leave is shorter than what they read, which the reader of lists of `ExactTOML.Model` needs, and so
each function here gives a position no earlier than where it starts.
-/

@[expose] public section

namespace ExactJSON.TOML

open String

variable {s : Slice}

/-! ### White space, newlines and comments -/

/-- `ws` at `p`: the position after the white space there. -/
def wsAt (p : s.Pos) : s.Pos := dropWhileAt wschar p

theorem wsAt_rest (p : s.Pos) : (wsAt p).rest = ws p.rest := dropWhileAt_rest wschar p

theorem le_wsAt (p : s.Pos) : p ≤ wsAt p := le_dropWhileAt wschar p

/-- `newline?` at `p`. -/
@[inline] def newlineAt? (p : s.Pos) : Option s.Pos :=
  match next? p with
  | some (c, q) =>
    match c with
    | '\n' => some q
    | '\r' =>
      match next? q with
      | some (d, r) => if d = '\n' then some r else none
      | none => none
    | _ => none
  | none => none

theorem newlineAt?_rest (p : s.Pos) : (newlineAt? p).map (·.rest) = newline? p.rest := by
  unfold newlineAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · rfl
    · split
      · rename_i d r h'
        rw [next?_some.mp h']
        split <;> simp_all [newline?]
      · rename_i h'
        rw [next?_none.mp h']
        rfl
    · rename_i h1 h2
      unfold newline?
      split <;> simp_all
  · rename_i h
    rw [next?_none.mp h]
    rfl

theorem lt_of_newlineAt? {p q : s.Pos} (h : newlineAt? p = some q) : p < q := by
  have e := newlineAt?_rest p
  rw [h, Option.map_some] at e
  rw [lt_iff_length]
  exact newline?_length e.symm

/-- `comment?` at `p`. -/
@[inline] def commentAt? (p : s.Pos) : Option s.Pos :=
  match next? p with
  | some (c, q) => if c = '#' then some (dropWhileAt nonEol q) else none
  | none => none

theorem commentAt?_rest (p : s.Pos) : (commentAt? p).map (·.rest) = comment? p.rest := by
  unfold commentAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      simp [comment?, dropWhileAt_rest]
    · unfold comment?
      split <;> simp_all
  · rename_i h
    rw [next?_none.mp h]
    rfl

theorem lt_of_commentAt? {p q : s.Pos} (h : commentAt? p = some q) : p < q := by
  have e := commentAt?_rest p
  rw [h, Option.map_some] at e
  rw [lt_iff_length]
  exact comment?_length e.symm

theorem commentAt?_getD (p : s.Pos) : ((commentAt? p).getD p).rest = (comment? p.rest).getD p.rest := by
  rw [← commentAt?_rest]
  cases commentAt? p <;> rfl

/-- `endOfLine?` at `p`. -/
def endOfLineAt? (p : s.Pos) : Option s.Pos :=
  if (commentAt? (wsAt p)).getD (wsAt p) = s.endPos then some s.endPos
  else newlineAt? ((commentAt? (wsAt p)).getD (wsAt p))

theorem endOfLineAt?_rest (p : s.Pos) : (endOfLineAt? p).map (·.rest) = endOfLine? p.rest := by
  have ht := commentAt?_getD (wsAt p)
  rw [wsAt_rest] at ht
  unfold endOfLineAt? endOfLine?
  rw [← ht]
  split
  · rename_i he
    rw [he, rest_endPos]
    simp [rest_endPos]
  · rename_i he
    split
    · rename_i e
      exact absurd (rest_eq_nil.mp e) he
    · exact newlineAt?_rest _

/-- `wscn` at `p`. -/
def wscnAt (p : s.Pos) : s.Pos :=
  match _h : next? p with
  | some (c, q) =>
    if wschar c then wscnAt q
    else
      match _h' : newlineAt? p with
      | some r => wscnAt r
      | none =>
        match _h'' : (commentAt? p).bind newlineAt? with
        | some r => wscnAt r
        | none => p
  | none => p
termination_by p
decreasing_by
  · exact lt_of_next? _h
  · exact lt_of_newlineAt? _h'
  · obtain ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.mp _h''
    exact Std.lt_trans (lt_of_commentAt? hu) (lt_of_newlineAt? hr)

theorem wscnAt_rest (p : s.Pos) : (wscnAt p).rest = wscn p.rest := by
  rw [wscnAt]
  split
  · rename_i c q h
    rw [next?_some.mp h, wscn.eq_2]
    split
    · rw [wscnAt_rest q]
    · have hn := newlineAt?_rest p
      rw [next?_some.mp h] at hn
      split
      · rename_i r hr
        rw [hr, Option.map_some] at hn
        split
        · rename_i r' hr'
          rw [hr'] at hn
          cases hn
          rw [wscnAt_rest r]
        · rename_i hr'
          rw [hr'] at hn
          cases hn
      · rename_i hr
        rw [hr, Option.map_none] at hn
        have hb : ((commentAt? p).bind newlineAt?).map (·.rest) = (comment? (c :: q.rest)).bind newline? := by
          rw [← next?_some.mp h, ← commentAt?_rest]
          cases commentAt? p with
          | none => rfl
          | some u => simp only [Option.bind_some, Option.map_some, newlineAt?_rest]
        split
        · rename_i r hr2
          rw [hr2, Option.map_some] at hb
          split
          · rename_i hr3
            rw [hr3] at hn
            cases hn
          · split
            · rename_i r' hr'
              rw [hr'] at hb
              cases hb
              rw [wscnAt_rest r]
            · rename_i hr'
              rw [hr'] at hb
              cases hb
        · rename_i hr2
          rw [hr2, Option.map_none] at hb
          split
          · rename_i hr3
            rw [hr3] at hn
            cases hn
          · split
            · rename_i r' hr'
              rw [hr'] at hb
              cases hb
            · rw [next?_some.mp h]
  · rename_i h
    rw [next?_none.mp h, wscn.eq_1]
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact lt_of_newlineAt? (by assumption)
    | (obtain ⟨u, hu, hr⟩ := Option.bind_eq_some_iff.mp (by assumption : (commentAt? p).bind newlineAt? = some _)
       exact Std.lt_trans (lt_of_commentAt? hu) (lt_of_newlineAt? hr))

/-- The position after the white space and newlines at `p`. -/
def wsNewlinesAt (p : s.Pos) : s.Pos :=
  match _h : next? p with
  | some (c, q) =>
    match c with
    | ' ' => wsNewlinesAt q
    | '\t' => wsNewlinesAt q
    | '\n' => wsNewlinesAt q
    | '\r' =>
      match _h' : next? q with
      | some (d, r) => if d = '\n' then wsNewlinesAt r else p
      | none => p
    | _ => p
  | none => p
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? _h
    | exact Slice.Pos.lt_trans (lt_of_next? _h) (lt_of_next? _h')

theorem wsNewlinesAt_rest (p : s.Pos) : (wsNewlinesAt p).rest = wsNewlines p.rest := by
  rw [wsNewlinesAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · rw [wsNewlinesAt_rest q, wsNewlines]
    · rw [wsNewlinesAt_rest q, wsNewlines]
    · rw [wsNewlinesAt_rest q, wsNewlines]
    · split
      · rename_i d r h'
        rw [next?_some.mp h']
        split
        · subst_vars
          rw [wsNewlinesAt_rest r, wsNewlines]
        · rw [next?_some.mp h, next?_some.mp h']
          unfold wsNewlines
          split <;> simp_all
      · rename_i h'
        rw [next?_some.mp h, next?_none.mp h']
        simp [wsNewlines]
    · rw [next?_some.mp h]
      unfold wsNewlines
      split <;> simp_all
  · rename_i h
    rw [next?_none.mp h]
    simp [wsNewlines]
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact Slice.Pos.lt_trans (lt_of_next? (by assumption)) (lt_of_next? (by assumption))

theorem le_wsNewlinesAt (p : s.Pos) : p ≤ wsNewlinesAt p := by
  rw [le_iff_length, wsNewlinesAt_rest]
  exact wsNewlines_length _

theorem newlineAt?_getD (p : s.Pos) : ((newlineAt? p).getD p).rest = (newline? p.rest).getD p.rest := by
  rw [← newlineAt?_rest]
  cases newlineAt? p <;> rfl

/-! ### Strings -/

/-- The character that the hexadecimal digits at `p`, `k` of them, give, and the position after them. -/
def hexAt? (p : s.Pos) (k : Nat) : Option (Char × s.Pos) :=
  match takeAt p k with
  | some (ds, q) => (codePoint? ds).map (·, q)
  | none => none

/-- The character that the escape after a backslash stands for, at `p`, and the position after it. -/
def escapeAt? (p : s.Pos) : Option (Char × s.Pos) :=
  match next? p with
  | some (e, q) =>
    match e with
    | 'x' => hexAt? q 2
    | 'u' => hexAt? q 4
    | 'U' => hexAt? q 8
    | _ => (escape? e).map (·, q)
  | none => none

theorem hexAt?_some {p q : s.Pos} {k : Nat} {c : Char} (h : hexAt? p k = some (c, q)) :
    ∃ ds, takeAt p k = some (ds, q) ∧ codePoint? ds = some c := by
  unfold hexAt? at h
  split at h
  · rename_i ds u hu
    obtain ⟨c', hc, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ds, hu, hc⟩
  · cases h

theorem lt_of_escapeAt? {p q : s.Pos} {c : Char} (h : escapeAt? p = some (c, q)) : p < q := by
  unfold escapeAt? at h
  split at h
  · rename_i e r hr
    have h1 := lt_of_next? hr
    split at h
    all_goals first
      | (obtain ⟨ds, ht, -⟩ := hexAt?_some h; exact Slice.Pos.lt_trans h1 (lt_of_takeAt ht (by decide)))
      | (obtain ⟨c', -, he⟩ := Option.map_eq_some_iff.mp h; cases he; exact h1)
  · cases h

theorem hexAt?_two (r : s.Pos) :
    (∃ a b u, r.rest = a :: b :: u.rest ∧ hexAt? r 2 = (codePoint? [a, b]).map (·, u)) ∨
      (hexAt? r 2 = none ∧ ∀ a b t, r.rest ≠ a :: b :: t) := by
  unfold hexAt?
  split
  · rename_i ds u hu
    obtain ⟨hl, hr⟩ := takeAt_some.mp hu
    match ds, hl with
    | [a, b], _ => exact .inl ⟨a, b, u, hr, rfl⟩
  · rename_i hu
    have := takeAt_none.mp hu
    refine .inr ⟨rfl, fun a b t e => ?_⟩
    rw [e] at this
    simp only [List.length_cons] at this
    omega

theorem hexAt?_four (r : s.Pos) :
    (∃ a b c d u, r.rest = a :: b :: c :: d :: u.rest ∧ hexAt? r 4 = (codePoint? [a, b, c, d]).map (·, u)) ∨
      (hexAt? r 4 = none ∧ ∀ a b c d t, r.rest ≠ a :: b :: c :: d :: t) := by
  unfold hexAt?
  split
  · rename_i ds u hu
    obtain ⟨hl, hr⟩ := takeAt_some.mp hu
    match ds, hl with
    | [a, b, c, d], _ => exact .inl ⟨a, b, c, d, u, hr, rfl⟩
  · rename_i hu
    have := takeAt_none.mp hu
    refine .inr ⟨rfl, fun a b c d t e => ?_⟩
    rw [e] at this
    simp only [List.length_cons] at this
    omega

theorem hexAt?_eight (r : s.Pos) :
    (∃ a b c d e f g h u, r.rest = a :: b :: c :: d :: e :: f :: g :: h :: u.rest ∧
        hexAt? r 8 = (codePoint? [a, b, c, d, e, f, g, h]).map (·, u)) ∨
      (hexAt? r 8 = none ∧ ∀ a b c d e f g h t, r.rest ≠ a :: b :: c :: d :: e :: f :: g :: h :: t) := by
  unfold hexAt?
  split
  · rename_i ds u hu
    obtain ⟨hl, hr⟩ := takeAt_some.mp hu
    match ds, hl with
    | [a, b, c, d, e, f, g, h], _ => exact .inl ⟨a, b, c, d, e, f, g, h, u, hr, rfl⟩
  · rename_i hu
    have := takeAt_none.mp hu
    refine .inr ⟨rfl, fun a b c d e f g h t e' => ?_⟩
    rw [e'] at this
    simp only [List.length_cons] at this
    omega

theorem escapeAt?_some {q r : s.Pos} {c : Char} (h : escapeAt? q = some (c, r)) :
    (∃ a b, q.rest = 'x' :: a :: b :: r.rest ∧ codePoint? [a, b] = some c) ∨
    (∃ a b d e, q.rest = 'u' :: a :: b :: d :: e :: r.rest ∧ codePoint? [a, b, d, e] = some c) ∨
    (∃ a b d e f g h i, q.rest = 'U' :: a :: b :: d :: e :: f :: g :: h :: i :: r.rest ∧
      codePoint? [a, b, d, e, f, g, h, i] = some c) ∨
    (∃ e, q.rest = e :: r.rest ∧ e ≠ 'x' ∧ e ≠ 'u' ∧ e ≠ 'U' ∧ escape? e = some c) := by
  unfold escapeAt? at h
  split at h
  · rename_i e u hn
    rw [next?_some.mp hn]
    split at h
    · rcases hexAt?_two u with ⟨a, b, w, hr, hx⟩ | ⟨hx, -⟩
      · rw [hx] at h
        obtain ⟨c', hc, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact .inl ⟨a, b, by rw [hr], hc⟩
      · rw [hx] at h
        cases h
    · rcases hexAt?_four u with ⟨a, b, d, e, w, hr, hx⟩ | ⟨hx, -⟩
      · rw [hx] at h
        obtain ⟨c', hc, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact .inr (.inl ⟨a, b, d, e, by rw [hr], hc⟩)
      · rw [hx] at h
        cases h
    · rcases hexAt?_eight u with ⟨a, b, d, e, f, g, i, j, w, hr, hx⟩ | ⟨hx, -⟩
      · rw [hx] at h
        obtain ⟨c', hc, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact .inr (.inr (.inl ⟨a, b, d, e, f, g, i, j, by rw [hr], hc⟩))
      · rw [hx] at h
        cases h
    · rename_i h1 h2 h3
      obtain ⟨c', hc, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact .inr (.inr (.inr ⟨e, rfl, h1, h2, h3, hc⟩))
  · cases h

theorem escapeAt?_none {q : s.Pos} (h : escapeAt? q = none) :
    (∃ a b t, q.rest = 'x' :: a :: b :: t ∧ codePoint? [a, b] = none) ∨
    (∃ a b d e t, q.rest = 'u' :: a :: b :: d :: e :: t ∧ codePoint? [a, b, d, e] = none) ∨
    (∃ a b d e f g h i t, q.rest = 'U' :: a :: b :: d :: e :: f :: g :: h :: i :: t ∧
      codePoint? [a, b, d, e, f, g, h, i] = none) ∨
    (∃ t, q.rest = 'x' :: t ∧ ∀ a b t', t ≠ a :: b :: t') ∨
    (∃ t, q.rest = 'u' :: t ∧ ∀ a b d e t', t ≠ a :: b :: d :: e :: t') ∨
    (∃ t, q.rest = 'U' :: t ∧ ∀ a b d e f g h i t', t ≠ a :: b :: d :: e :: f :: g :: h :: i :: t') ∨
    (∃ e t, q.rest = e :: t ∧ e ≠ 'x' ∧ e ≠ 'u' ∧ e ≠ 'U' ∧ escape? e = none) ∨
    q.rest = [] := by
  unfold escapeAt? at h
  split at h
  · rename_i e u hn
    rw [next?_some.mp hn]
    split at h
    · rcases hexAt?_two u with ⟨a, b, w, hr, hx⟩ | ⟨-, hr⟩
      · rw [hx] at h
        exact .inl ⟨a, b, w.rest, by rw [hr], by simpa using h⟩
      · exact .inr (.inr (.inr (.inl ⟨u.rest, rfl, hr⟩)))
    · rcases hexAt?_four u with ⟨a, b, d, e, w, hr, hx⟩ | ⟨-, hr⟩
      · rw [hx] at h
        exact .inr (.inl ⟨a, b, d, e, w.rest, by rw [hr], by simpa using h⟩)
      · exact .inr (.inr (.inr (.inr (.inl ⟨u.rest, rfl, hr⟩))))
    · rcases hexAt?_eight u with ⟨a, b, d, e, f, g, i, j, w, hr, hx⟩ | ⟨-, hr⟩
      · rw [hx] at h
        exact .inr (.inr (.inl ⟨a, b, d, e, f, g, i, j, w.rest, by rw [hr], by simpa using h⟩))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨u.rest, rfl, hr⟩)))))
    · rename_i h1 h2 h3
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, u.rest, rfl, h1, h2, h3, by simpa using h⟩))))))
  · rename_i hn
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (next?_none.mp hn)))))))

theorem basicString?_escape_some {q r : s.Pos} {c : Char} (h : escapeAt? q = some (c, r)) :
    basicString? ('\\' :: q.rest) = consText c (basicString? r.rest) := by
  rcases escapeAt?_some h with ⟨a, b, e, hc⟩ | ⟨a, b, d, f, e, hc⟩ | ⟨a, b, d, f, g, i, j, k, e, hc⟩ |
    ⟨x, e, h1, h2, h3, hc⟩ <;> rw [e]
  · rw [basicString?.eq_2, hc]
  · rw [basicString?.eq_3, hc]
  · rw [basicString?.eq_4, hc]
  · rw [basicString?.eq_5 _ _ (fun _ _ _ e _ => h1 e) (fun _ _ _ _ _ e _ => h2 e)
      (fun _ _ _ _ _ _ _ _ _ e _ => h3 e), hc]

theorem basicString?_escape_none {q : s.Pos} (h : escapeAt? q = none) : basicString? ('\\' :: q.rest) = none := by
  rcases escapeAt?_none h with ⟨a, b, t, e, hc⟩ | ⟨a, b, d, f, t, e, hc⟩ | ⟨a, b, d, f, g, i, j, k, t, e, hc⟩ |
    ⟨t, e, ht⟩ | ⟨t, e, ht⟩ | ⟨t, e, ht⟩ | ⟨x, t, e, h1, h2, h3, hc⟩ | e <;> rw [e]
  · rw [basicString?.eq_2, hc]
  · rw [basicString?.eq_3, hc]
  · rw [basicString?.eq_4, hc]
  · rw [basicString?.eq_5 _ _ (fun a b t' _ e => ht a b t' e) (by simp) (by simp)]
    rfl
  · rw [basicString?.eq_5 _ _ (by simp) (fun a b c d t' _ e => ht a b c d t' e) (by simp)]
    rfl
  · rw [basicString?.eq_5 _ _ (by simp) (by simp) (fun a b c d e f g h t' _ e' => ht a b c d e f g h t' e')]
    rfl
  · rw [basicString?.eq_5 _ _ (fun _ _ _ e _ => h1 e) (fun _ _ _ _ _ e _ => h2 e)
      (fun _ _ _ _ _ _ _ _ _ e _ => h3 e), hc]
  · rfl

theorem mlBasicBody?_escape_some {q r : s.Pos} {c : Char} (h : escapeAt? q = some (c, r)) :
    mlBasicBody? ('\\' :: q.rest) = consText c (mlBasicBody? r.rest) := by
  rcases escapeAt?_some h with ⟨a, b, e, hc⟩ | ⟨a, b, d, f, e, hc⟩ | ⟨a, b, d, f, g, i, j, k, e, hc⟩ |
    ⟨x, e, h1, h2, h3, hc⟩ <;> rw [e]
  · rw [mlBasicBody?.eq_4, hc]
  · rw [mlBasicBody?.eq_5, hc]
  · rw [mlBasicBody?.eq_6, hc]
  · rw [mlBasicBody?.eq_7 _ _ (fun _ _ _ e _ => h1 e) (fun _ _ _ _ _ e _ => h2 e)
      (fun _ _ _ _ _ _ _ _ _ e _ => h3 e), hc]

theorem mlBasicBody?_escape_none {q : s.Pos} (h : escapeAt? q = none) :
    mlBasicBody? ('\\' :: q.rest) = (newline? (ws q.rest)).bind fun t => mlBasicBody? (wsNewlines t) := by
  rcases escapeAt?_none h with ⟨a, b, t, e, hc⟩ | ⟨a, b, d, f, t, e, hc⟩ | ⟨a, b, d, f, g, i, j, k, t, e, hc⟩ |
    ⟨t, e, ht⟩ | ⟨t, e, ht⟩ | ⟨t, e, ht⟩ | ⟨x, t, e, h1, h2, h3, hc⟩ | e <;> rw [e]
  · rw [mlBasicBody?.eq_4, hc]
    rfl
  · rw [mlBasicBody?.eq_5, hc]
    rfl
  · rw [mlBasicBody?.eq_6, hc]
    rfl
  · rw [mlBasicBody?.eq_7 _ _ (fun a b t' _ e => ht a b t' e) (by simp) (by simp)]
    rfl
  · rw [mlBasicBody?.eq_7 _ _ (by simp) (fun a b c d t' _ e => ht a b c d t' e) (by simp)]
    rfl
  · rw [mlBasicBody?.eq_7 _ _ (by simp) (by simp) (fun a b c d e f g h t' _ e' => ht a b c d e f g h t' e')]
    rfl
  · rw [mlBasicBody?.eq_7 _ _ (fun _ _ _ e _ => h1 e) (fun _ _ _ _ _ e _ => h2 e)
      (fun _ _ _ _ _ _ _ _ _ e _ => h3 e), hc]
    dsimp only
    split <;> simp_all
  · rw [mlBasicBody?.eq_10 _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    rfl

theorem consText_push (c : Char) (o : Option (List Char × List Char)) (acc : String) :
    (consText c o).map (fun x => (acc.toList ++ x.1, x.2)) = o.map (fun x => ((acc.push c).toList ++ x.1, x.2)) := by
  cases o <;> simp [consText, String.toList_push]

/-- `basicString?` at `p`, after the text `acc`. -/
def basicAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) =>
    if c = '"' then some (acc, q)
    else if c = '\\' then
      match _h' : escapeAt? q with
      | some (e, r) => basicAt r (acc.push e)
      | none => none
    else if basicUnescaped c then basicAt q (acc.push c) else none
  | none => none
termination_by p
decreasing_by
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_escapeAt? _h')
  · exact lt_of_next? _h

theorem basicAt_rest (p : s.Pos) (acc : String) :
    (basicAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (basicString? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [basicAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      simp [basicString?]
    · rename_i h1
      split
      · subst_vars
        split
        · rename_i e r h'
          rw [basicAt_rest r, basicString?_escape_some h', consText_push]
        · rename_i h'
          rw [basicString?_escape_none h']
          rfl
      · rename_i h2
        rw [basicString?.eq_6 _ _ h1 (fun _ _ _ e _ => h2 e) (fun _ _ _ _ _ e _ => h2 e)
          (fun _ _ _ _ _ _ _ _ _ e _ => h2 e) (fun _ _ e _ => h2 e)]
        split
        · rw [basicAt_rest q, consText_push]
        · rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact Std.lt_trans (lt_of_next? (by assumption)) (lt_of_escapeAt? (by assumption))

/-- `literalString?` at `p`, after the text `acc`. -/
def literalAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) => if c = '\'' then some (acc, q) else if literalChar c then literalAt q (acc.push c) else none
  | none => none
termination_by p
decreasing_by exact lt_of_next? _h

theorem literalAt_rest (p : s.Pos) (acc : String) :
    (literalAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (literalString? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [literalAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      simp [literalString?]
    · rename_i h1
      rw [literalString?.eq_2 _ _ h1]
      split
      · rw [literalAt_rest q, consText_push]
      · rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl
termination_by p
decreasing_by exact lt_of_next? (by assumption)

/-- What closes a multi-line string at `q`, after a first delimiter `d`: two more, then up to two more, which are in
its text; that text, and the position after them. -/
def closeAt? (d : Char) (q : s.Pos) : Option (String × s.Pos) :=
  match matchAt? q [d, d] with
  | some r =>
    match matchAt? r [d, d] with
    | some u => some ((String.singleton d).push d, u)
    | none =>
      match matchAt? r [d] with
      | some u => some (String.singleton d, u)
      | none => some ("", r)
  | none => none

theorem closeAt?_some {d : Char} {q u : s.Pos} {t : String} (h : closeAt? d q = some (t, u)) :
    (q.rest = d :: d :: d :: d :: u.rest ∧ t.toList = [d, d]) ∨
    (q.rest = d :: d :: d :: u.rest ∧ (∀ r, u.rest ≠ d :: r) ∧ t.toList = [d]) ∨
    (q.rest = d :: d :: u.rest ∧ (∀ r, u.rest ≠ d :: d :: r) ∧ (∀ r, u.rest ≠ d :: r) ∧ t.toList = []) := by
  unfold closeAt? at h
  split at h
  · rename_i r hr
    have hr := matchAt?_some.mp hr
    split at h
    · rename_i u' hu
      cases h
      have hu := matchAt?_some.mp hu
      refine .inl ⟨by rw [hr, hu]; rfl, by simp [String.toList_push]⟩
    · rename_i hu
      have hu := matchAt?_none.mp hu
      split at h
      · rename_i u' hu'
        cases h
        have hu' := matchAt?_some.mp hu'
        refine .inr (.inl ⟨by rw [hr, hu']; rfl, fun r e => hu r ?_, by simp⟩)
        rw [hu', e]
        rfl
      · rename_i hu'
        cases h
        have hu' := matchAt?_none.mp hu'
        refine .inr (.inr ⟨by rw [hr]; rfl, fun r e => hu r (by rw [e]; rfl), fun r e => hu' r (by rw [e]; rfl),
          by simp⟩)
  · cases h

theorem closeAt?_none {d : Char} {q : s.Pos} (h : closeAt? d q = none) : ∀ r, q.rest ≠ d :: d :: r := by
  unfold closeAt? at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
  · rename_i hr
    exact fun r e => matchAt?_none.mp hr r (by rw [e]; rfl)

theorem mlBasicBody?_close_some {q u : s.Pos} {t : String} (h : closeAt? '"' q = some (t, u)) :
    mlBasicBody? ('"' :: q.rest) = some (t.toList, u.rest) := by
  rcases closeAt?_some h with ⟨e, ht⟩ | ⟨e, h1, ht⟩ | ⟨e, h1, h2, ht⟩ <;> rw [e, ht]
  · rw [mlBasicBody?.eq_1]
  · rw [mlBasicBody?.eq_2 _ (fun r e => h1 r e)]
  · rw [mlBasicBody?.eq_3 _ (fun r e => h1 r e) (fun r e => h2 r e)]

theorem mlBasicBody?_close_none {q : s.Pos} (h : closeAt? '"' q = none) :
    mlBasicBody? ('"' :: q.rest) = consText '"' (mlBasicBody? q.rest) := by
  have h' := closeAt?_none h
  rw [mlBasicBody?.eq_10 _ _ (fun r _ e => h' _ (by rw [e])) (fun r _ e => h' _ (by rw [e]))
    (fun r _ e => h' _ (by rw [e])) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  rfl

theorem mlLiteralBody?_close_some {q u : s.Pos} {t : String} (h : closeAt? '\'' q = some (t, u)) :
    mlLiteralBody? ('\'' :: q.rest) = some (t.toList, u.rest) := by
  rcases closeAt?_some h with ⟨e, ht⟩ | ⟨e, h1, ht⟩ | ⟨e, h1, h2, ht⟩ <;> rw [e, ht]
  · rw [mlLiteralBody?.eq_1]
  · rw [mlLiteralBody?.eq_2 _ (fun r e => h1 r e)]
  · rw [mlLiteralBody?.eq_3 _ (fun r e => h1 r e) (fun r e => h2 r e)]

theorem mlLiteralBody?_close_none {q : s.Pos} (h : closeAt? '\'' q = none) :
    mlLiteralBody? ('\'' :: q.rest) = consText '\'' (mlLiteralBody? q.rest) := by
  have h' := closeAt?_none h
  rw [mlLiteralBody?.eq_6 _ _ (fun r _ e => h' _ (by rw [e])) (fun r _ e => h' _ (by rw [e]))
    (fun r _ e => h' _ (by rw [e])) (by simp) (by simp)]
  rfl

/-- `mlBasicBody?` at `p`, after the text `acc`. -/
def mlBasicAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) =>
    if c = '"' then
      match closeAt? '"' q with
      | some (t, u) => some (acc ++ t, u)
      | none => mlBasicAt q (acc.push '"')
    else if c = '\\' then
      match _h' : escapeAt? q with
      | some (e, r) => mlBasicAt r (acc.push e)
      | none =>
        match _h'' : newlineAt? (wsAt q) with
        | some t => mlBasicAt (wsNewlinesAt t) acc
        | none => none
    else if c = '\n' then mlBasicAt q (acc.push '\n')
    else if c = '\r' then
      match _h' : next? q with
      | some (d, r) => if d = '\n' then mlBasicAt r (acc.push '\n') else none
      | none => none
    else if basicUnescaped c then mlBasicAt q (acc.push c) else none
  | none => none
termination_by p
decreasing_by
  · exact lt_of_next? _h
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_escapeAt? _h')
  · exact Std.lt_of_lt_of_le (Std.lt_trans (Std.lt_of_lt_of_le (lt_of_next? _h) (le_wsAt q))
      (lt_of_newlineAt? _h'')) (le_wsNewlinesAt t)
  · exact lt_of_next? _h
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_next? _h')
  · exact lt_of_next? _h

theorem mlBasicAt_rest (p : s.Pos) (acc : String) :
    (mlBasicAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (mlBasicBody? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [mlBasicAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      split
      · rename_i t u hc
        rw [mlBasicBody?_close_some hc]
        simp
      · rename_i hc
        rw [mlBasicBody?_close_none hc, mlBasicAt_rest q, consText_push]
    · rename_i h1
      split
      · subst_vars
        split
        · rename_i e r h'
          rw [mlBasicAt_rest r, mlBasicBody?_escape_some h', consText_push]
        · rename_i h'
          rw [mlBasicBody?_escape_none h']
          have hn := newlineAt?_rest (wsAt q)
          rw [wsAt_rest] at hn
          split
          · rename_i t ht
            rw [ht, Option.map_some] at hn
            rw [← hn, Option.bind_some, mlBasicAt_rest, wsNewlinesAt_rest]
          · rename_i ht
            rw [ht, Option.map_none] at hn
            rw [← hn]
            rfl
      · rename_i h2
        split
        · subst_vars
          rw [mlBasicBody?.eq_8, mlBasicAt_rest q, consText_push]
        · rename_i h3
          split
          · subst_vars
            split
            · rename_i d r h'
              rw [next?_some.mp h']
              split
              · subst_vars
                rw [mlBasicBody?.eq_9, mlBasicAt_rest r, consText_push]
              · rename_i h4
                rw [mlBasicBody?.eq_10 _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                  (by simp) (fun _ _ e => h4 (List.cons.inj e).1)]
                rfl
            · rename_i h'
              rw [next?_none.mp h', mlBasicBody?.eq_10 _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
                (by simp) (by simp) (by simp) (by simp)]
              rfl
          · rename_i h4
            rw [mlBasicBody?.eq_10 _ _ (fun _ e _ => h1 e) (fun _ e _ => h1 e) (fun _ e _ => h1 e)
              (fun _ _ _ e _ => h2 e) (fun _ _ _ _ _ e _ => h2 e) (fun _ _ _ _ _ _ _ _ _ e _ => h2 e)
              (fun _ _ e _ => h2 e) h3 (fun _ e _ => h4 e)]
            rw [show (c == '"') = false from by simp [h1], Bool.false_or]
            split
            · rw [mlBasicAt_rest q, consText_push]
            · rfl
  · rename_i h
    rw [next?_none.mp h]
    rw [mlBasicBody?.eq_11]
    rfl
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact Std.lt_trans (lt_of_next? (by assumption)) (lt_of_escapeAt? (by assumption))
    | exact Std.lt_trans (lt_of_next? (by assumption)) (lt_of_next? (by assumption))
    | exact Std.lt_of_lt_of_le (Std.lt_trans (Std.lt_of_lt_of_le (lt_of_next? (by assumption)) (le_wsAt _))
        (lt_of_newlineAt? (by assumption))) (le_wsNewlinesAt _)

/-- `mlLiteralBody?` at `p`, after the text `acc`. -/
def mlLiteralAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) =>
    if c = '\'' then
      match closeAt? '\'' q with
      | some (t, u) => some (acc ++ t, u)
      | none => mlLiteralAt q (acc.push '\'')
    else if c = '\n' then mlLiteralAt q (acc.push '\n')
    else if c = '\r' then
      match _h' : next? q with
      | some (d, r) => if d = '\n' then mlLiteralAt r (acc.push '\n') else none
      | none => none
    else if literalChar c then mlLiteralAt q (acc.push c) else none
  | none => none
termination_by p
decreasing_by
  · exact lt_of_next? _h
  · exact lt_of_next? _h
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_next? _h')
  · exact lt_of_next? _h

theorem mlLiteralAt_rest (p : s.Pos) (acc : String) :
    (mlLiteralAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (mlLiteralBody? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [mlLiteralAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      split
      · rename_i t u hc
        rw [mlLiteralBody?_close_some hc]
        simp
      · rename_i hc
        rw [mlLiteralBody?_close_none hc, mlLiteralAt_rest q, consText_push]
    · rename_i h1
      split
      · subst_vars
        rw [mlLiteralBody?.eq_4, mlLiteralAt_rest q, consText_push]
      · rename_i h3
        split
        · subst_vars
          split
          · rename_i d r h'
            rw [next?_some.mp h']
            split
            · subst_vars
              rw [mlLiteralBody?.eq_5, mlLiteralAt_rest r, consText_push]
            · rename_i h4
              rw [mlLiteralBody?.eq_6 _ _ (by simp) (by simp) (by simp) (by simp)
                (fun _ _ e => h4 (List.cons.inj e).1)]
              rfl
          · rename_i h'
            rw [next?_none.mp h', mlLiteralBody?.eq_6 _ _ (by simp) (by simp) (by simp) (by simp) (by simp)]
            rfl
        · rename_i h4
          rw [mlLiteralBody?.eq_6 _ _ (fun _ e _ => h1 e) (fun _ e _ => h1 e) (fun _ e _ => h1 e) h3
            (fun _ e _ => h4 e)]
          rw [show (c == '\'') = false from by simp [h1], Bool.false_or]
          split
          · rw [mlLiteralAt_rest q, consText_push]
          · rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact Std.lt_trans (lt_of_next? (by assumption)) (lt_of_next? (by assumption))

theorem map_nil_append (o : Option (List Char × List Char)) : o.map (fun x => ([] ++ x.1, x.2)) = o := by
  cases o <;> rfl

/-- `string?` at `p`. -/
def stringAt? (p : s.Pos) : Option (String × s.Pos) :=
  match next? p with
  | some (c, q) =>
    if c = '"' then
      match matchAt? q ['"', '"'] with
      | some r => mlBasicAt ((newlineAt? r).getD r) ""
      | none => basicAt q ""
    else if c = '\'' then
      match matchAt? q ['\'', '\''] with
      | some r => mlLiteralAt ((newlineAt? r).getD r) ""
      | none => literalAt q ""
    else none
  | none => none

theorem stringAt?_rest (p : s.Pos) : (stringAt? p).map (fun x => (x.1.toList, x.2.rest)) = string? p.rest := by
  unfold stringAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      split
      · rename_i r hr
        rw [matchAt?_some.mp hr, mlBasicAt_rest, newlineAt?_getD]
        exact map_nil_append _
      · rename_i hr
        rw [string?.eq_2 _ (fun r e => matchAt?_none.mp hr r e), basicAt_rest]
        exact map_nil_append _
    · rename_i h1
      split
      · subst_vars
        split
        · rename_i r hr
          rw [matchAt?_some.mp hr, mlLiteralAt_rest, newlineAt?_getD]
          exact map_nil_append _
        · rename_i hr
          rw [string?.eq_4 _ (fun r e => matchAt?_none.mp hr r e), literalAt_rest]
          exact map_nil_append _
      · rename_i h2
        rw [string?.eq_5 _ (fun _ e => h1 (List.cons.inj e).1) (fun _ e => h1 (List.cons.inj e).1)
          (fun _ e => h2 (List.cons.inj e).1) (fun _ e => h2 (List.cons.inj e).1)]
        rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-! ### Keys -/

/-- `simpleKey?` at `p`. -/
def simpleKeyAt? (p : s.Pos) : Option (String × s.Pos) :=
  match next? p with
  | some (c, q) =>
    if c = '"' then basicAt q ""
    else if c = '\'' then literalAt q ""
    else if unquotedKeyChar c then
      some ((s.slice p (dropWhileAt unquotedKeyChar p) (le_dropWhileAt _ p)).copy, dropWhileAt unquotedKeyChar p)
    else none
  | none => none

theorem ofList_map (o : Option (List Char × List Char)) {o' : Option (String × s.Pos)}
    (h : o'.map (fun x => (x.1.toList, x.2.rest)) = o.map (fun x => ([] ++ x.1, x.2))) :
    o'.map (fun x => (x.1, x.2.rest)) = o.map fun x => (String.ofList x.1, x.2) := by
  rw [map_nil_append] at h
  rw [← h]
  cases o' <;> simp

theorem simpleKeyAt?_rest (p : s.Pos) : (simpleKeyAt? p).map (fun x => (x.1, x.2.rest)) = simpleKey? p.rest := by
  unfold simpleKeyAt? simpleKey?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      exact ofList_map _ (basicAt_rest q "")
    · rename_i h1
      split
      · subst_vars
        exact ofList_map _ (literalAt_rest q "")
      · rename_i h2
        split
        · rename_i h3
          split
          · rename_i e
            exact absurd (List.cons.inj e).1 h1
          · rename_i e
            exact absurd (List.cons.inj e).1 h2
          · rw [ite_eq_right (by simp [List.takeWhile_cons_of_pos h3]), ← next?_some.mp h, ← dropWhileAt_rest,
              ← takeWhile_slice]
            simp
        · rename_i h3
          split
          · rename_i e
            exact absurd (List.cons.inj e).1 h1
          · rename_i e
            exact absurd (List.cons.inj e).1 h2
          · rw [ite_eq_left (by simp [List.takeWhile_cons_of_neg h3])]
            rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-! ### Numbers -/

/-- The digits `ds` after those of `a`, as digits in base `b` of the values that `val` gives them. -/
abbrev pushAll (val : Char → Nat) (b : Nat) (ds : List Char) (a : DigitAcc) : DigitAcc :=
  ds.foldl (fun a c => a.push b (val c)) a

theorem pushAll_digits (ds : List Char) : pushAll DigitAcc.digitValue 10 ds .empty = DigitAcc.ofDigits ds := rfl

/-- `moreDigits ok` at `p`: its digits after those of `a`, as digits in base `b` of the values that `val` gives them,
and the position after them. -/
def digitsLoopAt (ok : Char → Bool) (val : Char → Nat) (b : Nat) (p : s.Pos) (a : DigitAcc) : DigitAcc × s.Pos :=
  match _h : next? p with
  | some (c, q) =>
    if c = '_' then
      match _h' : next? q with
      | some (d, r) => if ok d then digitsLoopAt ok val b r (a.push b (val d)) else (a, p)
      | none => (a, p)
    else if ok c then digitsLoopAt ok val b q (a.push b (val c)) else (a, p)
  | none => (a, p)
termination_by p
decreasing_by
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_next? _h')
  · exact lt_of_next? _h

theorem digitsLoopAt_rest {ok : Char → Bool} (hu : ok '_' = false) (val : Char → Nat) (b : Nat) (p : s.Pos)
    (a : DigitAcc) :
    (fun x => (x.1, x.2.rest)) (digitsLoopAt ok val b p a) =
      (pushAll val b (moreDigits ok p.rest).1 a, (moreDigits ok p.rest).2) := by
  rw [digitsLoopAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      split
      · rename_i d r h'
        rw [next?_some.mp h', moreDigits.eq_1]
        split
        · rw [digitsLoopAt_rest hu val b r]
          rfl
        · simp [next?_some.mp h, next?_some.mp h']
      · rename_i h'
        rw [next?_none.mp h', moreDigits.eq_2 _ _ _ (by simp), hu]
        simp [next?_some.mp h, next?_none.mp h']
    · rename_i h1
      rw [moreDigits.eq_2 _ _ _ (fun _ _ e _ => h1 e)]
      split
      · rw [digitsLoopAt_rest hu val b q]
        rfl
      · simp [next?_some.mp h]
  · rename_i h
    simp [moreDigits, next?_none.mp h]
termination_by p
decreasing_by
  all_goals first
    | exact lt_of_next? (by assumption)
    | exact Std.lt_trans (lt_of_next? (by assumption)) (lt_of_next? (by assumption))

/-- `digits? ok` at `p`: its digits after those of `a`, as digits in base `b` of the values that `val` gives them,
and the position after them. -/
@[inline] def digitsAt? (ok : Char → Bool) (val : Char → Nat) (b : Nat) (a : DigitAcc) (p : s.Pos) :
    Option (DigitAcc × s.Pos) :=
  match next? p with
  | some (c, q) => if ok c then some (digitsLoopAt ok val b q (a.push b (val c))) else none
  | none => none

theorem digitsAt?_rest {ok : Char → Bool} (hu : ok '_' = false) (val : Char → Nat) (b : Nat) (a : DigitAcc)
    (p : s.Pos) :
    (digitsAt? ok val b a p).map (fun x => (x.1, x.2.rest)) =
      (digits? ok p.rest).map fun x => (pushAll val b x.1 a, x.2) := by
  unfold digitsAt?
  split
  · rename_i c q h
    rw [next?_some.mp h, digits?.eq_1]
    split
    · rw [Option.map_some, Option.map_some]
      have := digitsLoopAt_rest hu val b q (a.push b (val c))
      simp only at this
      rw [this]
      rfl
    · rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- What the digits that `x` and `y` map to the same rests, by `f` and `g`, give mapped by `k`. -/
theorem map_congr {α β γ δ : Type} {x : Option α} {y : Option β} {f : α → γ} {g : β → γ} (e : x.map f = y.map g)
    (k : γ → δ) : x.map (k ∘ f) = y.map (k ∘ g) := by
  rw [← Option.map_map, e, Option.map_map]

theorem baseValue_acc (base : Nat) (ds : List Char) :
    (pushAll DigitAcc.hexValue base ds .empty).value base = baseValue base ds := by
  rw [pushAll, DigitAcc.value_foldl, DigitAcc.value_empty]
  rfl

/-- The integer that the digits of a base `base` at `p`, by `ok`, write, and the position after them. -/
def baseDigitsAt? (ok : Char → Bool) (base : Nat) (p : s.Pos) : Option (Value × s.Pos) :=
  (digitsAt? ok DigitAcc.hexValue base .empty p).map fun x => (.integer (x.1.value base), x.2)

theorem baseDigitsAt?_rest {ok : Char → Bool} (hu : ok '_' = false) (base : Nat) (p : s.Pos) :
    (baseDigitsAt? ok base p).map (fun x => (x.1, x.2.rest)) =
      (digits? ok p.rest).map fun x => (.integer (baseValue base x.1), x.2) := by
  have e := map_congr (digitsAt?_rest hu DigitAcc.hexValue base .empty p) fun y => (Value.integer (y.1.value base), y.2)
  simp only [Function.comp_def, baseValue_acc] at e
  rw [baseDigitsAt?, Option.map_map]
  exact e

/-- `prefixed?` at `p`. -/
@[inline] def prefixedAt? (p : s.Pos) : Option (Value × s.Pos) :=
  match matchAt? p ['0', 'x'] with
  | some r => baseDigitsAt? (fun c => (Rfc8259.hexValue? c).isSome) 16 r
  | none =>
    match matchAt? p ['0', 'o'] with
    | some r => baseDigitsAt? (fun c => '0' ≤ c && c ≤ '7') 8 r
    | none =>
      match matchAt? p ['0', 'b'] with
      | some r => baseDigitsAt? (fun c => c == '0' || c == '1') 2 r
      | none => none

theorem prefixedAt?_rest (p : s.Pos) : (prefixedAt? p).map (fun x => (x.1, x.2.rest)) = prefixed? p.rest := by
  unfold prefixedAt?
  split
  · rename_i r hr
    rw [matchAt?_some.mp hr]
    exact baseDigitsAt?_rest (by decide) 16 r
  · rename_i hx
    split
    · rename_i r hr
      rw [matchAt?_some.mp hr]
      exact baseDigitsAt?_rest (by decide) 8 r
    · rename_i ho
      split
      · rename_i r hr
        rw [matchAt?_some.mp hr]
        exact baseDigitsAt?_rest (by decide) 2 r
      · rename_i hb
        rw [prefixed?.eq_4 _ (fun r e => matchAt?_none.mp hx r e) (fun r e => matchAt?_none.mp ho r e)
          (fun r e => matchAt?_none.mp hb r e)]
        rfl

/-- `sign` at `p`. -/
@[inline] def signAt (p : s.Pos) : Bool × s.Pos :=
  match next? p with
  | some (c, q) => if c = '-' then (true, q) else if c = '+' then (false, q) else (false, p)
  | none => (false, p)

theorem signAt_rest (p : s.Pos) : (fun x => (x.1, x.2.rest)) (signAt p) = sign p.rest := by
  unfold signAt
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      rfl
    · rename_i h1
      split
      · subst_vars
        rfl
      · rename_i h2
        rw [sign.eq_3 _ (fun _ e => h1 (List.cons.inj e).1) (fun _ e => h2 (List.cons.inj e).1)]
        simp [next?_some.mp h]
  · rename_i h
    simp [next?_none.mp h, sign]

theorem signAt_fst (p : s.Pos) : (signAt p).1 = (sign p.rest).1 := by
  rw [← signAt_rest]

theorem signAt_snd (p : s.Pos) : (signAt p).2.rest = (sign p.rest).2 := by
  rw [← signAt_rest]

/-- `unsignedDec?` at `p`: its digits, pushed. -/
@[inline] def unsignedDecAt? (p : s.Pos) : Option (DigitAcc × s.Pos) :=
  match next? p with
  | some (c, q) =>
    if c = '0' then some (DigitAcc.empty.push 10 (DigitAcc.digitValue '0'), q)
    else if '1' ≤ c && c ≤ '9' then
      some (digitsLoopAt Char.isDigit DigitAcc.digitValue 10 q (DigitAcc.empty.push 10 (DigitAcc.digitValue c)))
    else none
  | none => none

theorem unsignedDecAt?_rest (p : s.Pos) :
    (unsignedDecAt? p).map (fun x => (x.1, x.2.rest)) =
      (unsignedDec? p.rest).map fun x => (DigitAcc.ofDigits x.1, x.2) := by
  unfold unsignedDecAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      rfl
    · rename_i h1
      rw [unsignedDec?.eq_2 _ _ h1]
      split
      · rw [Option.map_some, Option.map_some]
        have := digitsLoopAt_rest (ok := Char.isDigit) (by decide) DigitAcc.digitValue 10 q
          (DigitAcc.empty.push 10 (DigitAcc.digitValue c))
        simp only at this
        rw [this]
        rfl
      · rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- The fraction of a decimal at `p` ([frac]), if there is one: its digits pushed after those of `a`, how many they
are, and the position after it. -/
@[inline] def fractionAt? (a : DigitAcc) (p : s.Pos) : Option (DigitAcc × Option Nat × s.Pos) :=
  match next? p with
  | some (c, t) =>
    if c = '.' then
      (digitsAt? Char.isDigit DigitAcc.digitValue 10 a t).map fun x => (x.1, some (x.1.count - a.count), x.2)
    else some (a, none, p)
  | none => some (a, none, p)

theorem fractionAt?_dot {a : DigitAcc} {p : s.Pos} {t : List Char} (h : p.rest = '.' :: t) :
    (fractionAt? a p).map (fun x => (x.1, x.2.1, x.2.2.rest)) =
      (digits? Char.isDigit t).map fun x => (pushAll DigitAcc.digitValue 10 x.1 a, some x.1.length, x.2) := by
  obtain ⟨q, hq, rfl⟩ := next?_of_rest h
  simp only [fractionAt?, hq, ↓reduceIte, Option.map_map]
  have e := map_congr (digitsAt?_rest (ok := Char.isDigit) (by decide) DigitAcc.digitValue 10 a q)
    fun y => (y.1, some (y.1.count - a.count), y.2)
  simp only [Function.comp_def, pushAll, DigitAcc.count_foldl, Nat.add_sub_cancel_left] at e
  exact e

theorem fractionAt?_other {a : DigitAcc} {p : s.Pos} (h : ∀ t, p.rest = '.' :: t → False) :
    (fractionAt? a p).map (fun x => (x.1, x.2.1, x.2.2.rest)) = some (a, none, p.rest) := by
  unfold fractionAt?
  split
  · rename_i c q hq
    rw [ite_eq_right (fun e => h q.rest (by rw [next?_some.mp hq, e]))]
    rfl
  · rfl

/-- The exponent of a decimal at `p` ([exp]), if there is one: its value, and the position after it. -/
@[inline] def exponentAt? (p : s.Pos) : Option (Option Int × s.Pos) :=
  match next? p with
  | some (e, t) =>
    if e == 'e' || e == 'E' then
      (digitsAt? Char.isDigit DigitAcc.digitValue 10 .empty (signAt t).2).map fun x =>
        (some (if (signAt t).1 then -(x.1.value 10 : Int) else x.1.value 10), x.2)
    else some (none, p)
  | none => some (none, p)

theorem exponentAt?_e {p : s.Pos} {e : Char} {t : List Char} (h : p.rest = e :: t)
    (he : (e == 'e' || e == 'E') = true) :
    (exponentAt? p).map (fun x => (x.1, x.2.rest)) =
      (digits? Char.isDigit (sign t).2).map fun x =>
        (some (if (sign t).1 then -(Rfc8259.digitsValue x.1 : Int) else Rfc8259.digitsValue x.1), x.2) := by
  obtain ⟨q, hq, rfl⟩ := next?_of_rest h
  rw [exponentAt?, hq]
  simp only [he, ite_true, Option.map_map, Function.comp_def]
  have e := map_congr (digitsAt?_rest (ok := Char.isDigit) (by decide) DigitAcc.digitValue 10 .empty (signAt q).2)
    fun y => (some (if (signAt q).1 then -(y.1.value 10 : Int) else y.1.value 10), y.2)
  simp only [Function.comp_def, pushAll_digits, DigitAcc.value_digits, signAt_snd, signAt_fst] at e ⊢
  exact e

theorem exponentAt?_other {p : s.Pos} {e : Char} {t : List Char} (h : p.rest = e :: t)
    (he : ¬(e == 'e' || e == 'E') = true) :
    (exponentAt? p).map (fun x => (x.1, x.2.rest)) = some (none, p.rest) := by
  obtain ⟨q, hq, rfl⟩ := next?_of_rest h
  rw [exponentAt?, hq]
  simp only [he]
  rfl

theorem exponentAt?_nil {p : s.Pos} (h : p.rest = []) :
    (exponentAt? p).map (fun x => (x.1, x.2.rest)) = some (none, []) := by
  rw [exponentAt?, next?_none.mpr h]
  simp [h]

/-- `decimal?` at `p`. -/
def decimalAt? (p : s.Pos) : Option (Value × s.Pos) := do
  let (a, r) ← unsignedDecAt? (signAt p).2
  let (a, fraction, r) ← fractionAt? a r
  let (exponent, r) ← exponentAt? r
  return (numberOfAcc (signAt p).1 a fraction exponent, r)

/-- Binding options that map to the same thing, by `h` and `h'`, to functions that agree on what does. -/
theorem bind_sim {α α' β γ δ : Type} {o : Option α} {o' : Option α'} {h : α → γ} {h' : α' → γ}
    (e : o.map h = o'.map h') {f : α → Option β} {g : β → δ} {f' : α' → Option δ}
    (hf : ∀ a a', h a = h' a' → (f a).map g = f' a') : (o.bind f).map g = o'.bind f' := by
  cases o <;> cases o' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e
  · rfl
  · exact hf _ _ e

theorem map_bind {α β γ δ : Type} {o : Option α} {f : α → Option β} {g : β → δ} {h : α → γ}
    {f' : γ → Option δ} (hf : ∀ a, (f a).map g = f' (h a)) : (o.bind f).map g = (o.map h).bind f' := by
  cases o <;> simp [hf]

theorem decimalAt?_rest (p : s.Pos) : (decimalAt? p).map (fun x => (x.1, x.2.rest)) = decimal? p.rest := by
  unfold decimalAt? decimal?
  refine bind_sim (h := fun x => (x.1, x.2.rest)) (h' := fun x => (DigitAcc.ofDigits x.1, x.2))
    (by rw [unsignedDecAt?_rest, signAt_snd]) ?_
  rintro ⟨a, r⟩ ⟨whole, r'⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hk : ∀ (fraction : Option (List Char)) (r₂ : s.Pos),
      Option.map (fun x => (x.1, x.2.rest)) ((exponentAt? r₂).bind fun z =>
        pure (numberOfAcc (signAt p).1 (DigitAcc.ofDigits (whole ++ fraction.getD [])) (fraction.map List.length)
          z.1, z.2)) =
      match r₂.rest with
      | e :: t =>
        if (e == 'e' || e == 'E') = true then
          (Option.map (fun p => (some (if (sign t).1 = true then -(Rfc8259.digitsValue p.1 : Int)
            else Rfc8259.digitsValue p.1), p.2)) (digits? Char.isDigit (sign t).2)).bind fun z =>
              pure (Rfc8259.numberOf (sign p.rest).1 whole fraction z.1, z.2)
        else (some (none, r₂.rest)).bind fun z => pure (Rfc8259.numberOf (sign p.rest).1 whole fraction z.1, z.2)
      | [] => (some (none, [])).bind fun z => pure (Rfc8259.numberOf (sign p.rest).1 whole fraction z.1, z.2) := by
    intro fraction r₂
    have hz : ∀ z : Option Int × s.Pos, Option.map (fun x => (x.1, x.2.rest))
        (pure (numberOfAcc (signAt p).1 (DigitAcc.ofDigits (whole ++ fraction.getD [])) (fraction.map List.length)
          z.1, z.2)) = pure (Rfc8259.numberOf (sign p.rest).1 whole fraction z.1, z.2.rest) := by
      intro z
      simp only [pure, Option.map_some, signAt_fst, numberOf_acc]
    split
    · rename_i e t ht
      split
      · rename_i hc
        rw [← exponentAt?_e ht hc]
        exact map_bind hz
      · rename_i hc
        rw [← exponentAt?_other ht hc]
        exact map_bind hz
    · rename_i ht
      rw [← exponentAt?_nil ht]
      exact map_bind hz
  dsimp only
  split
  · rename_i t ht
    refine bind_sim (h := fun x : DigitAcc × Option Nat × s.Pos => (x.1, x.2.1, x.2.2.rest))
      (h' := fun x : Option (List Char) × List Char =>
        (DigitAcc.ofDigits (whole ++ x.1.getD []), x.1.map List.length, x.2)) ?_ ?_
    · rw [fractionAt?_dot ht, Option.map_map]
      congr
      funext x
      simp [DigitAcc.ofDigits_append, pushAll]
    · rintro ⟨a', fr, r₂⟩ ⟨fraction, r₂'⟩ e₂
      simp only [Prod.mk.injEq] at e₂
      obtain ⟨rfl, rfl, rfl⟩ := e₂
      exact hk fraction r₂
  · rename_i ht
    refine bind_sim (h := fun x : DigitAcc × Option Nat × s.Pos => (x.1, x.2.1, x.2.2.rest))
      (h' := fun x : Option (List Char) × List Char =>
        (DigitAcc.ofDigits (whole ++ x.1.getD []), x.1.map List.length, x.2)) ?_ ?_
    · rw [fractionAt?_other ht]
      simp
    · rintro ⟨a', fr, r₂⟩ ⟨fraction, r₂'⟩ e₂
      simp only [Prod.mk.injEq] at e₂
      obtain ⟨rfl, rfl, rfl⟩ := e₂
      exact hk fraction r₂

/-! ### Dates and times -/

/-- `LocalDate.read?` at `p`. -/
@[inline] def localDateAt? (p : s.Pos) : Option (LocalDate × s.Pos) :=
  if anyAt (· == '-') (dropAt p 4) then
    match takeAt p 10 with
    | some (cs, q) => (LocalDate.read? cs).map fun x => (x.1, q)
    | none => none
  else none

theorem localDateAt?_rest (p : s.Pos) :
    (localDateAt? p).map (fun x => (x.1, x.2.rest)) = LocalDate.read? p.rest := by
  unfold localDateAt?
  rw [anyAt_rest, dropAt_rest]
  by_cases hg : (p.rest.drop 4).head?.any (· == '-') = false
  · rw [ite_eq_right (by rw [hg]; decide),
      LocalDate.read?.eq_2 _ (fun _ _ _ _ _ _ _ _ _ e => by rw [e] at hg; cases hg)]
    rfl
  rw [ite_eq_left (Bool.eq_true_of_ne_false hg)]
  split
  · rename_i cs q h
    obtain ⟨hl, hr⟩ := takeAt_some.mp h
    rw [hr]
    match cs, hl with
    | [a, b, c, d, e, f, g, i, j, k], _ =>
      simp only [List.cons_append, List.nil_append]
      by_cases he : e = '-' ∧ i = '-'
      · obtain ⟨rfl, rfl⟩ := he
        simp only [LocalDate.read?]
        split <;> simp
      · rw [LocalDate.read?.eq_2 _ (by intros; simp_all), LocalDate.read?.eq_2 _ (by intros; simp_all)]
        rfl
  · rename_i h
    have := takeAt_none.mp h
    rw [LocalDate.read?.eq_2 _ (fun _ _ _ _ _ _ _ _ _ e => by rw [e] at this; simp at this; omega)]
    rfl

/-- Only the first nine digits of a fraction of a second count. -/
theorem nanoseconds_take (l : List Char) : Calendar.nanoseconds (l.take 9) = Calendar.nanoseconds l := by
  unfold Calendar.nanoseconds
  rw [List.take_append, List.take_append, List.take_take, List.length_take, Nat.min_self,
    show 9 - min 9 l.length = 9 - l.length by omega]

/-- `Calendar.seconds` at `p`: the fraction's first nine digits, and the position after all of them. -/
def secondsAt (p : s.Pos) : Nat × Nat × s.Pos :=
  match takeAt p 3 with
  | some (cs, r) =>
    match cs with
    | [':', a, b] =>
      match Calendar.digits? [a, b] with
      | some second =>
        match next? r with
        | some (d, u) =>
          if d = '.' then
            match next? u with
            | some (c, _) =>
              if c.isDigit then
                (second, Calendar.nanoseconds (takeWhileAt Char.isDigit u 9), dropWhileAt Char.isDigit u)
              else (second, 0, r)
            | none => (second, 0, r)
          else (second, 0, r)
        | none => (second, 0, r)
      | none => (0, 0, p)
    | _ => (0, 0, p)
  | none => (0, 0, p)

theorem secondsAt_rest (p : s.Pos) :
    (fun x => (x.1, x.2.1, x.2.2.rest)) (secondsAt p) = Calendar.seconds p.rest := by
  unfold secondsAt
  split
  · rename_i cs r h
    obtain ⟨hl, hr⟩ := takeAt_some.mp h
    match cs, hl with
    | [x, a, b], _ =>
      simp only [List.cons_append, List.nil_append] at hr
      by_cases hx : x = ':'
      · subst hx
        simp only
        split
        · rename_i second hs
          split
          · rename_i d u hu
            have hu' := next?_some.mp hu
            split
            · subst_vars
              split
              · rename_i c w hw
                have hw' := next?_some.mp hw
                split
                · rename_i hc
                  rw [hr, hu', hw', Calendar.seconds.eq_1 _ _ _ _ _ hs, ite_eq_left hc, takeWhileAt_eq,
                    nanoseconds_take, dropWhileAt_rest, hw', List.takeWhile_cons_of_pos hc,
                    List.dropWhile_cons_of_pos hc]
                · rename_i hc
                  rw [hr, hu', hw', Calendar.seconds.eq_1 _ _ _ _ _ hs, ite_eq_right hc]
              · rename_i hw
                rw [hr, hu', next?_none.mp hw, Calendar.seconds.eq_2 _ _ _ _ hs (by simp)]
            · rename_i hd
              rw [hr, hu', Calendar.seconds.eq_2 _ _ _ _ hs (by intros; simp_all)]
          · rename_i hu
            rw [hr, next?_none.mp hu, Calendar.seconds.eq_2 _ _ _ _ hs (by simp)]
        · rename_i hs
          rw [hr, Calendar.seconds.eq_3 _ _ _ hs]
      · rw [hr, Calendar.seconds.eq_4 _ (by intros; simp_all)]
        split
        · rename_i e
          simp_all
        · simp [hr]
  · rename_i h
    have := takeAt_none.mp h
    rw [Calendar.seconds.eq_4 _ (fun _ _ _ e => by rw [e] at this; simp only [List.length_cons] at this; omega)]

theorem secondsAt_fst (p : s.Pos) : (secondsAt p).1 = (Calendar.seconds p.rest).1 := by
  rw [← secondsAt_rest]

theorem secondsAt_snd_fst (p : s.Pos) : (secondsAt p).2.1 = (Calendar.seconds p.rest).2.1 := by
  rw [← secondsAt_rest]

theorem secondsAt_snd_snd (p : s.Pos) : (secondsAt p).2.2.rest = (Calendar.seconds p.rest).2.2 := by
  rw [← secondsAt_rest]

/-- `LocalTime.read?` at `p`. -/
@[inline] def localTimeAt? (p : s.Pos) : Option (LocalTime × s.Pos) :=
  if anyAt (· == ':') (dropAt p 2) then
    match takeAt p 5 with
    | some (cs, q) =>
      match cs with
      | [h₁, h₂, ':', m₁, m₂] =>
        match Calendar.digits? [h₁, h₂], Calendar.digits? [m₁, m₂] with
        | some hour, some minute =>
          if v : LocalTime.Valid hour minute (secondsAt q).1 (secondsAt q).2.1 then
            some (⟨hour, minute, (secondsAt q).1, (secondsAt q).2.1, v⟩, (secondsAt q).2.2)
          else none
        | _, _ => none
      | _ => none
    | none => none
  else none

theorem localTimeAt?_rest (p : s.Pos) :
    (localTimeAt? p).map (fun x => (x.1, x.2.rest)) = LocalTime.read? p.rest := by
  unfold localTimeAt?
  rw [anyAt_rest, dropAt_rest]
  by_cases hg : (p.rest.drop 2).head?.any (· == ':') = false
  · rw [ite_eq_right (by rw [hg]; decide), LocalTime.read?.eq_2 _ (fun _ _ _ _ _ e => by rw [e] at hg; cases hg)]
    rfl
  rw [ite_eq_left (Bool.eq_true_of_ne_false hg)]
  split
  · rename_i cs q h
    obtain ⟨hl, hr⟩ := takeAt_some.mp h
    rw [hr]
    match cs, hl with
    | [a, b, c, d, e], _ =>
      simp only [List.cons_append, List.nil_append]
      by_cases hc : c = ':'
      · subst hc
        simp only [LocalTime.read?, secondsAt_fst, secondsAt_snd_fst]
        cases Calendar.digits? [a, b] <;> cases Calendar.digits? [d, e] <;> try rfl
        simp only
        split <;> simp [secondsAt_snd_snd]
      · rw [LocalTime.read?.eq_2 _ (by intros; simp_all)]
        split
        · simp_all
        · rfl
  · rename_i h
    have := takeAt_none.mp h
    rw [LocalTime.read?.eq_2 _ (fun _ _ _ _ _ e => by rw [e] at this; simp only [List.length_cons] at this; omega)]
    rfl

/-- `Calendar.offset?` at `p`. -/
def offsetAt? (p : s.Pos) : Option (Int × s.Pos) :=
  match next? p with
  | some (c, q) =>
    if c = 'Z' then some (0, q)
    else if c = 'z' then some (0, q)
    else
      match takeAt q 5 with
      | some (cs, r) =>
        match cs with
        | [h₁, h₂, ':', m₁, m₂] =>
          if c == '+' || c == '-' then
            match Calendar.digits? [h₁, h₂], Calendar.digits? [m₁, m₂] with
            | some hours, some minutes =>
              if hours ≤ 23 ∧ minutes ≤ 59 then
                some ((if c == '-' then -1 else 1) * ((hours * 60 + minutes : Nat) : Int), r)
              else none
            | _, _ => none
          else none
        | _ => none
      | none => none
  | none => none

theorem offsetAt?_rest (p : s.Pos) :
    (offsetAt? p).map (fun x => (x.1, x.2.rest)) = Calendar.offset? p.rest := by
  unfold offsetAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      rfl
    · rename_i h1
      split
      · subst_vars
        rfl
      · rename_i h2
        split
        · rename_i cs r ht
          obtain ⟨hl, hr⟩ := takeAt_some.mp ht
          rw [hr]
          match cs, hl with
          | [a, b, d, e, f], _ =>
            simp only [List.cons_append, List.nil_append]
            by_cases hd : d = ':'
            · subst hd
              rw [Calendar.offset?.eq_3 _ _ _ _ _ _ h1 h2]
              simp only
              split
              · cases Calendar.digits? [a, b] <;> cases Calendar.digits? [e, f] <;> try rfl
                simp only
                split <;> rfl
              · rfl
            · rw [Calendar.offset?.eq_4 _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
              split
              · simp_all
              · rfl
        · rename_i ht
          have := takeAt_none.mp ht
          rw [Calendar.offset?.eq_4 _ (by intros; simp_all) (by intros; simp_all)
            (fun _ _ _ _ _ _ e => by
              simp only [List.cons.injEq] at e
              rw [e.2] at this
              simp only [List.length_cons] at this
              omega)]
          rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- `DateTime.read?` at `p`. -/
def dateTimeAt? (p : s.Pos) : Option (DateTime × s.Pos) :=
  match localDateAt? p with
  | some (d, q) =>
    match next? q with
    | some (c, r) =>
      match (if c == 'T' || c == 't' || c == ' ' then localTimeAt? r else none) with
      | some (t, u) =>
        match offsetAt? u with
        | some (o, w) => if h : o.natAbs < 24 * 60 then some (.offsetDateTime ⟨d, t, o, h⟩, w) else none
        | none => some (.localDateTime ⟨d, t⟩, u)
      | none => some (.localDate d, q)
    | none => some (.localDate d, q)
  | none => (localTimeAt? p).map fun x => (.localTime x.1, x.2)

theorem dateTimeAt?_rest (p : s.Pos) :
    (dateTimeAt? p).map (fun x => (x.1, x.2.rest)) = DateTime.read? p.rest := by
  rw [dateTimeAt?, DateTime.read?, ← localDateAt?_rest]
  cases localDateAt? p with
  | none =>
    simp only [Option.map_none]
    rw [← localTimeAt?_rest]
    cases localTimeAt? p <;> rfl
  | some x =>
    obtain ⟨d, q⟩ := x
    simp only [Option.map_some]
    cases hn : next? q with
    | none => simp [next?_none.mp hn]
    | some y =>
      obtain ⟨c, r⟩ := y
      simp only [next?_some.mp hn]
      have ht : (if (c == 'T' || c == 't' || c == ' ') = true then LocalTime.read? r.rest else none) =
          (if (c == 'T' || c == 't' || c == ' ') = true then localTimeAt? r else none).map
            (fun x => (x.1, x.2.rest)) := by
        split
        · rw [localTimeAt?_rest]
        · rfl
      rw [ht]
      cases (if (c == 'T' || c == 't' || c == ' ') = true then localTimeAt? r else none) with
      | none => simp [next?_some.mp hn]
      | some z =>
        obtain ⟨t, u⟩ := z
        simp only [Option.map_some]
        rw [← offsetAt?_rest]
        cases offsetAt? u with
        | none => rfl
        | some w =>
          obtain ⟨o, w⟩ := w
          simp only [Option.map_some]
          split <;> rfl

/-! ### Scalars -/

/-- `scalar?` at `p`. -/
def scalarAt? (p : s.Pos) : Option (Value × s.Pos) :=
  match stringAt? p with
  | some (t, r) => some (.string t, r)
  | none =>
    match matchAt? p ['t', 'r', 'u', 'e'] with
    | some r => some (.boolean true, r)
    | none =>
      match matchAt? p ['f', 'a', 'l', 's', 'e'] with
      | some r => some (.boolean false, r)
      | none =>
        match dateTimeAt? p with
        | some (d, r) => some (.string d.text, r)
        | none => (prefixedAt? p).or (decimalAt? p)

theorem scalarAt?_rest (p : s.Pos) : (scalarAt? p).map (fun x => (x.1, x.2.rest)) = scalar? p.rest := by
  have hs := stringAt?_rest p
  unfold scalarAt?
  split
  · rename_i t r h
    rw [h] at hs
    rw [scalar?.eq_1 _ _ _ hs.symm]
    simp
  · rename_i h
    rw [h] at hs
    split
    · rename_i r hr
      rw [matchAt?_some.mp hr]
      rfl
    · rename_i ht
      split
      · rename_i r hr
        rw [matchAt?_some.mp hr]
        rfl
      · rename_i hf
        rw [scalar?.eq_4 _ (fun r e => matchAt?_none.mp ht r e) (fun r e => matchAt?_none.mp hf r e) hs.symm,
          ← dateTimeAt?_rest]
        cases dateTimeAt? p with
        | some x => rfl
        | none =>
          simp only [Option.map_none]
          rw [Option.map_or, prefixedAt?_rest, decimalAt?_rest]

/-! ### What the grammar's functions leave is shorter than what they read -/

theorem consText_eq_some {c : Char} {o : Option (List Char × List Char)} {t r : List Char}
    (h : consText c o = some (t, r)) : ∃ t', o = some (t', r) ∧ t = c :: t' := by
  cases o with
  | none => cases h
  | some p =>
    simp only [consText, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.1, by rw [← h.2], h.1.symm⟩

theorem basicString?_length {s t r : List Char} (h : basicString? s = some (t, r)) : r.length < s.length := by
  fun_induction basicString? s generalizing t r
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (rename_i ih; obtain ⟨t', h', -⟩ := consText_eq_some h; have := ih h'; simp only [List.length_cons]; omega)

theorem literalString?_length {s t r : List Char} (h : literalString? s = some (t, r)) : r.length < s.length := by
  fun_induction literalString? s generalizing t r
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (rename_i ih; obtain ⟨t', h', -⟩ := consText_eq_some h; have := ih h'; simp only [List.length_cons]; omega)

theorem mlBasicBody?_length {s t r : List Char} (h : mlBasicBody? s = some (t, r)) : r.length < s.length := by
  fun_induction mlBasicBody? s generalizing t r
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (rename_i ih; obtain ⟨t', h', -⟩ := consText_eq_some h; have := ih h'; simp only [List.length_cons]; omega)
    | (rename_i e r' _ _ _ _ u hu ih
       have := ih h
       have := newline?_length hu
       have := ws_length (e :: r')
       have := wsNewlines_length u
       simp only [List.length_cons] at *
       omega)

theorem mlLiteralBody?_length {s t r : List Char} (h : mlLiteralBody? s = some (t, r)) : r.length < s.length := by
  fun_induction mlLiteralBody? s generalizing t r
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (rename_i ih; obtain ⟨t', h', -⟩ := consText_eq_some h; have := ih h'; simp only [List.length_cons]; omega)

theorem newline?_getD_length (r : List Char) : ((newline? r).getD r).length ≤ r.length := by
  cases h : newline? r with
  | none => simp
  | some t => have := newline?_length h; simp; omega

theorem string?_length {s t r : List Char} (h : string? s = some (t, r)) : r.length < s.length := by
  unfold string? at h
  split at h
  · have := mlBasicBody?_length h
    have := newline?_getD_length ‹_›
    simp only [List.length_cons]
    omega
  · have := basicString?_length h
    simp only [List.length_cons]
    omega
  · have := mlLiteralBody?_length h
    have := newline?_getD_length ‹_›
    simp only [List.length_cons]
    omega
  · have := literalString?_length h
    simp only [List.length_cons]
    omega
  · cases h

theorem simpleKey?_length {s r : List Char} {k : String} (h : simpleKey? s = some (k, r)) : r.length < s.length := by
  unfold simpleKey? at h
  split at h
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := basicString?_length hp
    simp only [List.length_cons]
    omega
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := literalString?_length hp
    simp only [List.length_cons]
    omega
  · split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases s with
      | nil => simp at hne
      | cons c s =>
        simp only [List.takeWhile_cons] at hne
        split at hne
        · rename_i hc
          simp only [List.dropWhile_cons, hc, ite_true, List.length_cons]
          have := (List.dropWhile_suffix (l := s) unquotedKeyChar).length_le
          omega
        · simp at hne

theorem moreDigits_length (ok : Char → Bool) (s : List Char) : (moreDigits ok s).2.length ≤ s.length := by
  fun_induction moreDigits ok s <;> simp only [List.length_cons, List.length_nil] at * <;> omega

theorem digits?_length {ok : Char → Bool} {s ds r : List Char} (h : digits? ok s = some (ds, r)) :
    r.length < s.length := by
  unfold digits? at h
  split at h
  · split at h
    · rename_i c s' _
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := moreDigits_length ok s'
      simp only [List.length_cons]
      omega
    · cases h
  · cases h

theorem prefixed?_length {s r : List Char} {v : Value} (h : prefixed? s = some (v, r)) : r.length < s.length := by
  unfold prefixed? at h
  split at h <;>
    first
    | cases h
    | (obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at he
       obtain ⟨-, rfl⟩ := he
       have := digits?_length hp
       simp only [List.length_cons]
       omega)

theorem sign_length (s : List Char) : (sign s).2.length ≤ s.length := by
  unfold sign
  split <;> simp

theorem unsignedDec?_length {s ds r : List Char} (h : unsignedDec? s = some (ds, r)) : r.length < s.length := by
  unfold unsignedDec? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · split at h
    · rename_i c s' _ hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := moreDigits_length Char.isDigit s'
      simp only [List.length_cons]
      omega
    · cases h
  · cases h

theorem decimal?_length {s r : List Char} {v : Value} (h : decimal? s = some (v, r)) : r.length ≤ s.length := by
  unfold decimal? at h
  have l0 := sign_length s
  cases h1 : unsignedDec? (sign s).2 with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨whole, r1⟩ := p
    have l1 := unsignedDec?_length h1
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i t
      cases h2 : digits? Char.isDigit t with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨fr, r2⟩ := q
        have l2 := digits?_length h2
        simp only [h2, Option.map_some, Option.bind_some] at h
        split at h
        · rename_i e t2
          split at h
          · cases h3 : digits? Char.isDigit (sign t2).2 with
            | none => simp [h3] at h
            | some q =>
              obtain ⟨ex, r3⟩ := q
              have := digits?_length h3
              have := sign_length t2
              simp only [h3, Option.map_some, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              simp only [List.length_cons] at *
              omega
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            simp only [List.length_cons] at *
            omega
        · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          simp
    · split at h
      · rename_i e t2 _
        split at h
        · cases h3 : digits? Char.isDigit (sign t2).2 with
          | none => simp [h3] at h
          | some q =>
            obtain ⟨ex, r3⟩ := q
            have := digits?_length h3
            have := sign_length t2
            simp only [h3, Option.map_some, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            simp only [List.length_cons] at *
            omega
        · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          omega
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp

theorem scalar?_length {s r : List Char} {v : Value} (h : scalar? s = some (v, r)) : r.length ≤ s.length := by
  unfold scalar? at h
  split at h
  · rename_i t r' hs
    cases h
    exact Nat.le_of_lt (string?_length hs)
  · cases h
    simp only [List.length_cons] <;> omega
  · cases h
    simp only [List.length_cons] <;> omega
  · split at h
    · rename_i d r' hd
      cases h
      exact Nat.le_of_lt (DateTime.read?_length hd)
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact Nat.le_of_lt (prefixed?_length h)
      · exact decimal?_length h

theorem wscn_length (s : List Char) : (wscn s).length ≤ s.length := by
  fun_induction wscn s
  all_goals first
    | (simp; done)
    | (rename_i ih; simp only [List.length_cons] at *; omega)
    | (rename_i r hr ih; have := newline?_length hr; simp only [List.length_cons] at *; omega)
    | (rename_i r hr ih
       obtain ⟨u, hu, hr'⟩ := Option.bind_eq_some_iff.mp hr
       have := comment?_length hu
       have := newline?_length hr'
       simp only [List.length_cons] at *
       omega)
    | (simp only [List.length_cons]; omega)

theorem endOfLine?_length {s r : List Char} (h : endOfLine? s = some r) : r.length < s.length ∨ s = [] := by
  unfold endOfLine? at h
  have hw := ws_length s
  have ht : ((comment? (ws s)).getD (ws s)).length ≤ (ws s).length := by
    cases hc : comment? (ws s) with
    | none => simp
    | some u => have := comment?_length hc; simp; omega
  generalize (comment? (ws s)).getD (ws s) = t at h ht
  cases t with
  | nil =>
    cases h
    cases s with
    | nil => exact .inr rfl
    | cons c s => exact .inl (by simp)
  | cons c t =>
    have := newline?_length (s := c :: t) h
    exact .inl (by omega)

theorem endOfLine?_length_le {s r : List Char} (h : endOfLine? s = some r) : r.length ≤ s.length := by
  rcases endOfLine?_length h with h' | rfl
  · omega
  · cases h
    exact Nat.le_refl _

/-! ### Where the functions leave the text -/

theorem le_wscnAt (p : s.Pos) : p ≤ wscnAt p := by
  rw [le_iff_length, wscnAt_rest]
  exact wscn_length _

theorem le_of_endOfLineAt? {p q : s.Pos} (h : endOfLineAt? p = some q) : p ≤ q := by
  have e := endOfLineAt?_rest p
  rw [h, Option.map_some] at e
  rw [le_iff_length]
  exact endOfLine?_length_le e.symm

theorem lt_of_endOfLineAt? {p q : s.Pos} (h : endOfLineAt? p = some q) (hp : p ≠ s.endPos) : p < q := by
  have e := endOfLineAt?_rest p
  rw [h, Option.map_some] at e
  rw [lt_iff_length]
  rcases endOfLine?_length e.symm with h' | h'
  · exact h'
  · exact absurd (rest_eq_nil.mp h') hp

theorem lt_of_simpleKeyAt? {p q : s.Pos} {k : String} (h : simpleKeyAt? p = some (k, q)) : p < q := by
  have e := simpleKeyAt?_rest p
  rw [h, Option.map_some] at e
  rw [lt_iff_length]
  exact simpleKey?_length e.symm

theorem le_of_scalarAt? {p q : s.Pos} {v : Value} (h : scalarAt? p = some (v, q)) : p ≤ q := by
  have e := scalarAt?_rest p
  rw [h, Option.map_some] at e
  rw [le_iff_length]
  exact scalar?_length e.symm

end ExactJSON.TOML

end
