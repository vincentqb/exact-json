module

public import ExactJSON.YAML.Grammar
public import Solution.ExactJSON.TextReader

/-!
The lexical functions that the reader runs, over the positions of a text (`ExactJSON.TextReader`). Each reads, from a
position, what a function of `ExactYAML.Grammar` reads from the rest of the text there, and gives the position after it:
mapped to rests, it is that function (`quotedAt?_rest`, `plainAt?_rest`, `literalAt?_rest`, and the like). Each runs in
time linear in what it reads, without deep recursion, and builds only what it gives: a scalar as a `String`. A plain
scalar is resolved by the core schema from its text (`resolveS`), which goes through its characters as a list only when
it could be other than a string and is short: a longer one it reads at its positions (`decimalAt?_eq`, `basedAt?_eq`),
pushing the digits of a number into a `DigitAcc`, in time about linear in them. What the grammar's functions leave is
shorter than what they read, which the reader of lists of `ExactYAML.Model` needs, and so each function here gives a
position no earlier than where it starts.
-/

@[expose] public section

namespace ExactJSON.YAML

theorem restOfLine?_length_le {sol : Bool} {s r : List Char} (h : restOfLine? sol s = some r) :
    r.length ≤ s.length := by
  cases s with
  | nil =>
    simp only [restOfLine?, List.dropWhile_nil, lineEnd?, Option.some.injEq] at h
    simp [← h]
  | cons c t => exact Nat.le_of_lt (restOfLine?_length h (List.cons_ne_nil c t))

/-! ### Equal to the grammar's functions -/

/-- The condition on which a plain scalar goes on with the white space and character `c` after it, then `u`. -/
abbrev plainGoes (inFlow : Bool) (s : List Char) (c : Char) (u : List Char) : Bool :=
  (plainSafe inFlow c && c != ':' && c != '#') || (c == '#' && !s.head?.any white) ||
    (c == ':' && u.head?.any (plainSafe inFlow))

theorem plainRest_cons {inFlow : Bool} {s u : List Char} {c : Char} (h : s.dropWhile white = c :: u) :
    plainRest inFlow s = if plainGoes inFlow s c u then
      (s.takeWhile white ++ c :: (plainRest inFlow u).1, (plainRest inFlow u).2) else ([], s) := by
  rw [plainRest]
  split
  · rename_i h'
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem plainRest_nil {inFlow : Bool} {s : List Char} (h : s.dropWhile white = []) : plainRest inFlow s = ([], s) := by
  rw [plainRest]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rfl

theorem singleQuoted?_length {s t r : List Char} (h : singleQuoted? s = some (t, r)) : r.length < s.length := by
  fun_induction singleQuoted? s generalizing t r with
  | case1 r' ih =>
    cases hq : singleQuoted? r' with
    | none => simp [hq] at h
    | some p =>
      simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ih
      obtain ⟨-, rfl⟩ := h
      have := ih rfl
      simp only [List.length_cons]
      omega
  | case2 r' _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | case3 c r' _ _ _ ih =>
    cases hq : singleQuoted? r' with
    | none => simp [hq] at h
    | some p =>
      simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ih
      obtain ⟨-, rfl⟩ := h
      have := ih rfl
      simp only [List.length_cons]
      omega
  | case4 => cases h
  | case5 => cases h

theorem consText_eq_some {c : Char} {o : Option (List Char × List Char)} {t r : List Char}
    (h : consText c o = some (t, r)) : ∃ t', o = some (t', r) ∧ t = c :: t' := by
  cases o with
  | none => cases h
  | some p =>
    simp only [consText, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.1, by rw [← h.2], h.1.symm⟩

theorem doubleQuoted?_length {s t r : List Char} (h : doubleQuoted? s = some (t, r)) : r.length < s.length := by
  fun_induction doubleQuoted? s generalizing t r
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp)
    | (rename_i ih
       obtain ⟨t', ho, -⟩ := consText_eq_some h
       have := ih ho
       simp only [List.length_cons] at *
       omega)

theorem plainRest_append (inFlow : Bool) (s : List Char) : s = (plainRest inFlow s).1 ++ (plainRest inFlow s).2 := by
  cases h : s.dropWhile white with
  | nil => rw [plainRest_nil h]; rfl
  | cons c u =>
    rw [plainRest_cons h]
    split
    · have ih := plainRest_append inFlow u
      simp only [List.append_assoc, List.cons_append]
      rw [← ih, ← h, List.takeWhile_append_dropWhile]
    · rfl
termination_by s.length
decreasing_by
  have := dropWhile_length_le white s
  rw [h] at this
  simp only [List.length_cons] at this
  omega

theorem plain?_append {inFlow : Bool} {s t r : List Char} (h : plain? inFlow s = some (t, r)) :
    s = t ++ r ∧ t ≠ [] := by
  cases s with
  | nil => cases h
  | cons c u =>
    simp only [plain?] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rw [List.cons_append, ← plainRest_append], List.cons_ne_nil _ _⟩
    · cases h

theorem plain?_length {inFlow : Bool} {s t r : List Char} (h : plain? inFlow s = some (t, r)) :
    r.length < s.length := by
  obtain ⟨hs, hne⟩ := plain?_append h
  rw [hs, List.length_append]
  have := List.length_pos_iff.mpr hne
  omega

theorem quoted?_length {s t r : List Char} (h : quoted? s = some (t, r)) : r.length < s.length := by
  unfold quoted? at h
  split at h
  · have := singleQuoted?_length h
    simp only [List.length_cons]
    omega
  · have := doubleQuoted?_length h
    simp only [List.length_cons]
    omega
  · cases h

theorem literalLines_some {ind : Nat} {s l r : List Char} (h : line s = (l, some r)) :
    literalLines ind s =
      if l.length ≤ ind ∧ l.all (· == ' ') then (literalLines ind r).map fun p => ('\n' :: p.1, p.2.1, p.2.2)
      else if ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar then
        (literalLines ind r).map fun p => (l.drop ind ++ '\n' :: p.1, true, p.2.2)
      else some ([], false, s) := by
  rw [literalLines]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem literalLines_none {ind : Nat} {s l : List Char} (h : line s = (l, none)) :
    literalLines ind s =
      if l ≠ [] ∧ ((l.length ≤ ind ∧ l.all (· == ' ')) ∨ (ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar))
      then none else some ([], false, s) := by
  rw [literalLines]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl

theorem splitDocument_some {s l r : List Char} (h : line s = (l, some r)) :
    splitDocument s = if marker r then (s.take (s.length - r.length), r)
      else (s.take (s.length - r.length) ++ (splitDocument r).1, (splitDocument r).2) := by
  rw [splitDocument]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem splitDocument_none {s l : List Char} (h : line s = (l, none)) : splitDocument s = (s, []) := by
  rw [splitDocument]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rfl

/-! ### What the lexical functions leave of their input -/

theorem commentLines_length (s : List Char) : (commentLines s).length ≤ s.length := by
  match s with
  | [] => simp [commentLines]
  | c :: t =>
    rw [commentLines]
    split
    · rename_i r h
      have := commentLines_length r
      have := restOfLine?_length h (List.cons_ne_nil c t)
      omega
    · exact Nat.le_refl _
termination_by s.length
decreasing_by exact restOfLine?_length ‹_› (List.cons_ne_nil c t)

theorem linePrefix?_length {n : Int} {s t : List Char} (h : linePrefix? n s = some t) : t.length ≤ s.length := by
  unfold linePrefix? at h
  split at h
  · cases h
    exact dropWhile_length_le _ _
  · cases h

theorem linePrefix?_eq {n : Int} {s t : List Char} (h : linePrefix? n s = some t) :
    t = s.dropWhile white ∧ n ≤ indentOf s := by
  unfold linePrefix? at h
  split at h
  · cases h
    exact ⟨rfl, ‹_›⟩
  · cases h

theorem separate?_length {n : Int} {s t : List Char} (h : separate? n s = some t) : t.length ≤ s.length := by
  unfold separate? at h
  split at h
  · rename_i r hr
    have := linePrefix?_length h
    have := commentLines_length r
    have := restOfLine?_length_le hr
    omega
  · split at h
    · cases h
      exact dropWhile_length_le _ _
    · cases h

theorem sep_length (n : Int) (s : List Char) : (sep n s).length ≤ s.length := by
  unfold sep
  cases h : separate? n s with
  | none => exact Nat.le_refl _
  | some t => exact separate?_length h

theorem lineAt_eq {k : Nat} {s u : List Char} (h : lineAt k s = some u) :
    u = s.drop k ∧ indentOf s = k ∧ (s.drop k).head?.any nsChar = true := by
  unfold lineAt at h
  split at h
  · cases h
    exact ⟨rfl, ‹_ ∧ _›.1, ‹_ ∧ _›.2⟩
  · cases h

theorem lineAt_length {k : Nat} {s u : List Char} (h : lineAt k s = some u) : u.length ≤ s.length := by
  rw [(lineAt_eq h).1, List.length_drop]
  omega

theorem blockKey?_length {s t : List Char} {key : String} (h : blockKey? s = some (key, t)) : t.length < s.length := by
  unfold blockKey? at h
  cases hq : quoted? s with
  | some p =>
    rw [hq] at h
    cases h
    exact quoted?_length hq
  | none =>
    cases hp : plain? false s with
    | none => rw [hq, hp] at h; cases h
    | some p =>
      obtain ⟨t', r⟩ := p
      rw [hq, hp] at h
      simp only at h
      split at h
      · cases h
        obtain ⟨hs, hne⟩ := plain?_append hp
        rw [hs, List.length_append]
        have := List.length_pos_iff.mpr hne
        omega
      · cases h

/-- The indentation indicator of a block header at the head of `s`, and the rest. -/
def headerDigit : List Char → Option Nat × List Char
  | c :: r => if '1' ≤ c ∧ c ≤ '9' then (some (c.toNat - 48), r) else (none, c :: r)
  | [] => (none, [])

/-- The chomping indicator of a block header at the head of `s`, and the rest. -/
def headerChomping : List Char → Chomping × List Char
  | '-' :: r => (.strip, r)
  | '+' :: r => (.keep, r)
  | r => (.clip, r)

theorem header_eq (s : List Char) : header s =
    match headerDigit s with
    | (some m, r) => (some m, (headerChomping r).1, (headerChomping r).2)
    | (none, r) => ((headerDigit (headerChomping r).2).1, (headerChomping r).1, (headerDigit (headerChomping r).2).2) :=
  rfl

theorem headerDigit_length (s : List Char) : (headerDigit s).2.length ≤ s.length := by
  unfold headerDigit
  split
  · split <;> simp
  · simp

theorem headerChomping_length (s : List Char) : (headerChomping s).2.length ≤ s.length := by
  unfold headerChomping
  split <;> simp

theorem header_length (s : List Char) : (header s).2.2.length ≤ s.length := by
  rw [header_eq]
  have h1 := headerDigit_length s
  split
  · rename_i m r h
    rw [h] at h1
    have := headerChomping_length r
    simp only at h1 ⊢
    omega
  · rename_i r h
    rw [h] at h1
    have := headerChomping_length r
    have := headerDigit_length (headerChomping r).2
    simp only at h1 ⊢
    omega

theorem literalLines_length {ind : Nat} {s t r : List Char} {text : Bool}
    (h : literalLines ind s = some (t, text, r)) : r.length ≤ s.length := by
  cases hl : line s with
  | mk l o =>
    cases o with
    | none =>
      rw [literalLines_none hl] at h
      split at h
      · cases h
      · cases h
        exact Nat.le_refl _
    | some r' =>
      have := line_length hl
      rw [literalLines_some hl] at h
      split at h
      · cases h' : literalLines ind r' with
        | none => rw [h'] at h; cases h
        | some p =>
          obtain ⟨t', text', r''⟩ := p
          rw [h'] at h
          cases h
          have := literalLines_length h'
          dsimp only
          omega
      · split at h
        · cases h' : literalLines ind r' with
          | none => rw [h'] at h; cases h
          | some p =>
            obtain ⟨t', text', r''⟩ := p
            rw [h'] at h
            cases h
            have := literalLines_length h'
            dsimp only
            omega
        · cases h
          exact Nat.le_refl _
termination_by s.length
decreasing_by all_goals assumption

theorem trail_length (ind : Nat) (s : List Char) : (trail ind s).length ≤ s.length := by
  unfold trail
  split
  · split
    · rename_i r hr
      have := commentLines_length r
      have := restOfLine?_length_le hr
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem literal?_length {n : Int} {s r : List Char} {text : String} (h : literal? n s = some (text, r)) :
    r.length ≤ s.length := by
  unfold literal? at h
  have hh := header_length s
  cases hu : restOfLine? false (header s).2.2 with
  | none => simp [hu] at h
  | some u =>
    have hu' := restOfLine?_length_le hu
    have key : ∀ ind, ((literalLines ind u).bind fun lines =>
        some (String.ofList (chomp (header s).2.1 lines.1 lines.2.1), trail ind lines.2.2)) = some (text, r) →
        r.length ≤ s.length := by
      intro ind hb
      rw [Option.bind_eq_some_iff] at hb
      obtain ⟨⟨t, b, r'⟩, hl, hb⟩ := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      have := literalLines_length hl
      have := trail_length ind r'
      omega
    simp only [hu, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · split at h
      · exact key _ (by simpa using h)
      · simp at h
    · rw [Option.bind_eq_some_iff] at h
      obtain ⟨ind, -, h⟩ := h
      exact key ind h

theorem sep_lt {n : Int} {s r : List Char} {c : Char} (h : sep n s = c :: r) : r.length < s.length := by
  have := sep_length n s
  rw [h, List.length_cons] at this
  omega

theorem dropWhile_white_length {s : List Char} (h : s.head?.any white = true) :
    (s.dropWhile white).length < s.length := by
  cases s with
  | nil => cases h
  | cons c t =>
    simp only [List.head?_cons, Option.any_some] at h
    rw [List.dropWhile_cons_of_pos h]
    have := dropWhile_length_le white t
    simp only [List.length_cons]
    omega

theorem indentOf_le (s : List Char) : indentOf s ≤ s.length :=
  (List.takeWhile_prefix _).length_le

theorem drop_indentOf_length {s : List Char} (h : 1 ≤ indentOf s) : (s.drop (indentOf s)).length < s.length := by
  have := indentOf_le s
  rw [List.length_drop]
  omega

theorem drop_indentOf_le (s : List Char) : (s.drop (indentOf s)).length ≤ s.length := by
  rw [List.length_drop]
  omega

/-! ## At a position of the text -/

open String

variable {s : Slice}

/-! ### Lines -/

/-- `lineBreak?` at `p`. -/
def lineBreakAt? (p : s.Pos) : Option s.Pos :=
  match next? p with
  | some (c, q) =>
    if c = '\r' then
      match next? q with
      | some (d, r) => if d = '\n' then some r else some q
      | none => some q
    else if c = '\n' then some q
    else none
  | none => none

theorem lineBreakAt?_rest (p : s.Pos) : (lineBreakAt? p).map (·.rest) = lineBreak? p.rest := by
  unfold lineBreakAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    split
    · subst_vars
      split
      · rename_i d r h'
        rw [next?_some.mp h']
        split
        · subst_vars
          rfl
        · rename_i hd
          rw [lineBreak?.eq_2 _ (fun _ e => hd (List.cons.inj e).1), ← next?_some.mp h']
          rfl
      · rename_i h'
        show some q.rest = _
        rw [next?_none.mp h']
        rfl
    · rename_i h1
      split
      · subst_vars
        rfl
      · rename_i h2
        rw [lineBreak?.eq_4 _ (fun _ e => h1 (List.cons.inj e).1) (fun _ e => h1 (List.cons.inj e).1)
          (fun _ e => h2 (List.cons.inj e).1)]
        rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- `lineEnd?` at `p`. -/
def lineEndAt? (p : s.Pos) : Option s.Pos := if p = s.endPos then some p else lineBreakAt? p

theorem lineEndAt?_rest (p : s.Pos) : (lineEndAt? p).map (·.rest) = lineEnd? p.rest := by
  unfold lineEndAt? lineEnd?
  split
  · subst_vars
    simp [rest_endPos]
  · rename_i h
    split
    · rename_i e
      exact absurd (rest_eq_nil.mp e) h
    · exact lineBreakAt?_rest p

/-- `restOfLine? sol` at `p`. -/
def restOfLineAt? (sol : Bool) (p : s.Pos) : Option s.Pos :=
  match next? (dropWhileAt white p) with
  | some (c, u) =>
    if c = '#' then
      if sol || anyAt white p then lineEndAt? (dropWhileAt nbChar u) else none
    else lineEndAt? (dropWhileAt white p)
  | none => lineEndAt? (dropWhileAt white p)

theorem restOfLineAt?_rest (sol : Bool) (p : s.Pos) :
    (restOfLineAt? sol p).map (·.rest) = restOfLine? sol p.rest := by
  unfold restOfLineAt?
  rw [restOfLine?, ← dropWhileAt_rest, ← anyAt_rest]
  split
  · rename_i c u h
    rw [next?_some.mp h]
    by_cases hc : c = '#'
    · subst hc
      simp only [↓reduceIte]
      by_cases hw : (sol || anyAt white p) = true
      · rw [ite_eq_left hw, ite_eq_left hw, lineEndAt?_rest, dropWhileAt_rest]
      · rw [ite_eq_right hw, ite_eq_right hw]
        rfl
    · simp only [hc, ↓reduceIte]
      rw [lineEndAt?_rest, next?_some.mp h]
      split
      · rename_i u' e
        exact absurd (List.cons.inj e).1 hc
      · rfl
  · rename_i h
    rw [lineEndAt?_rest, next?_none.mp h]

theorem restOfLineAt?_some {sol : Bool} {p r : s.Pos} (h : restOfLineAt? sol p = some r) :
    restOfLine? sol p.rest = some r.rest := by
  rw [← restOfLineAt?_rest, h]
  rfl

theorem restOfLineAt?_none {sol : Bool} {p : s.Pos} (h : restOfLineAt? sol p = none) :
    restOfLine? sol p.rest = none := by
  rw [← restOfLineAt?_rest, h]
  rfl

theorem le_of_restOfLineAt? {sol : Bool} {p r : s.Pos} (h : restOfLineAt? sol p = some r) : p ≤ r := by
  rw [le_iff_length]
  exact restOfLine?_length_le (restOfLineAt?_some h)

theorem lt_of_restOfLineAt? {sol : Bool} {p r : s.Pos} (h : restOfLineAt? sol p = some r) (hp : p ≠ s.endPos) :
    p < r := by
  rw [lt_iff_length]
  exact restOfLine?_length (restOfLineAt?_some h) (fun e => hp (rest_eq_nil.mp e))

/-- `commentLines` at `p`. -/
def commentLinesAt (p : s.Pos) : s.Pos :=
  if hp : p = s.endPos then p
  else
    match hr : restOfLineAt? true p with
    | some r =>
      have : p < r := lt_of_restOfLineAt? hr hp
      commentLinesAt r
    | none => p
termination_by p

theorem commentLinesAt_rest (p : s.Pos) : (commentLinesAt p).rest = commentLines p.rest := by
  rw [commentLinesAt]
  split
  · subst_vars
    rw [rest_endPos, commentLines]
  · rename_i hp
    obtain ⟨c, t, e⟩ : ∃ c t, p.rest = c :: t := ⟨_, _, rest_next p hp⟩
    rw [e, commentLines]
    split
    · rename_i r hr
      have hr' := restOfLineAt?_some hr
      rw [e] at hr'
      split
      · rename_i r' h'
        rw [hr'] at h'
        cases h'
        have hlt := lt_of_restOfLineAt? hr hp
        exact commentLinesAt_rest r
      · rename_i h'
        rw [hr'] at h'
        cases h'
    · rename_i hr
      have hr' := restOfLineAt?_none hr
      rw [e] at hr'
      split
      · rename_i r' h'
        rw [hr'] at h'
        cases h'
      · exact e
termination_by p
decreasing_by assumption

theorem le_commentLinesAt (p : s.Pos) : p ≤ commentLinesAt p := by
  rw [le_iff_length, commentLinesAt_rest]
  exact commentLines_length _

/-! ### Indentation and separation -/

theorem drop_indentOf (l : List Char) : l.drop (indentOf l) = l.dropWhile (· == ' ') := by
  have h := List.takeWhile_append_dropWhile (p := (· == ' ')) (l := l)
  calc l.drop (indentOf l)
      = (l.takeWhile (· == ' ') ++ l.dropWhile (· == ' ')).drop (l.takeWhile (· == ' ')).length := by
        rw [h]; rfl
    _ = l.dropWhile (· == ' ') := List.drop_left

/-- `indentOf` at `p`. -/
def indentAt (p : s.Pos) : Nat := countAt (· == ' ') p 0

theorem indentAt_eq (p : s.Pos) : indentAt p = indentOf p.rest := by
  simp [indentAt, countAt_eq, indentOf]

/-- The position after the spaces at `p`, where the text after its indentation starts. -/
def spacesAt (p : s.Pos) : s.Pos := dropWhileAt (· == ' ') p

theorem spacesAt_rest (p : s.Pos) : (spacesAt p).rest = p.rest.drop (indentOf p.rest) := by
  rw [spacesAt, dropWhileAt_rest, drop_indentOf]

theorem le_spacesAt (p : s.Pos) : p ≤ spacesAt p := le_dropWhileAt _ p

/-- `linePrefix? n` at `p`. -/
def linePrefixAt? (n : Int) (p : s.Pos) : Option s.Pos :=
  if n ≤ indentAt p then some (dropWhileAt white p) else none

theorem linePrefixAt?_rest (n : Int) (p : s.Pos) : (linePrefixAt? n p).map (·.rest) = linePrefix? n p.rest := by
  unfold linePrefixAt? linePrefix?
  rw [indentAt_eq]
  split <;> simp [dropWhileAt_rest]

/-- `separate? n` at `p`. -/
def separateAt? (n : Int) (p : s.Pos) : Option s.Pos :=
  match restOfLineAt? false p with
  | some r => linePrefixAt? n (commentLinesAt r)
  | none => if anyAt white p then some (dropWhileAt white p) else none

theorem separateAt?_rest (n : Int) (p : s.Pos) : (separateAt? n p).map (·.rest) = separate? n p.rest := by
  unfold separateAt? separate?
  split
  · rename_i r h
    rw [restOfLineAt?_some h, linePrefixAt?_rest, commentLinesAt_rest]
  · rename_i h
    rw [restOfLineAt?_none h, anyAt_rest]
    split <;> simp [dropWhileAt_rest]

/-- `sep n` at `p`. -/
def sepAt (n : Int) (p : s.Pos) : s.Pos := (separateAt? n p).getD p

theorem sepAt_rest (n : Int) (p : s.Pos) : (sepAt n p).rest = sep n p.rest := by
  unfold sepAt sep
  rw [← separateAt?_rest]
  cases separateAt? n p <;> rfl

theorem le_sepAt (n : Int) (p : s.Pos) : p ≤ sepAt n p := by
  rw [le_iff_length, sepAt_rest]
  exact sep_length n _

/-! ### Quoted scalars -/

theorem consText_push (c : Char) (o : Option (List Char × List Char)) (acc : String) :
    (consText c o).map (fun x => (acc.toList ++ x.1, x.2)) = o.map (fun x => ((acc.push c).toList ++ x.1, x.2)) := by
  cases o <;> simp [consText, String.toList_push]

/-- `singleQuoted?` at `p`, after the text `acc`. -/
def singleAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) =>
    if c = '\'' then
      match _h' : next? q with
      | some (d, r) => if d = '\'' then singleAt r (acc.push '\'') else some (acc, q)
      | none => some (acc, q)
    else if jsonChar c then singleAt q (acc.push c)
    else none
  | none => none
termination_by p
decreasing_by
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_next? _h')
  · exact lt_of_next? _h

theorem singleAt_rest (p : s.Pos) (acc : String) :
    (singleAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (singleQuoted? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [singleAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    by_cases hc : c = '\''
    · subst hc
      simp only [↓reduceIte]
      split
      · rename_i d r h'
        rw [next?_some.mp h']
        by_cases hd : d = '\''
        · subst hd
          simp only [↓reduceIte]
          have hlt : p < r := Std.lt_trans (lt_of_next? h) (lt_of_next? h')
          rw [singleQuoted?.eq_1, singleAt_rest r (acc.push '\'')]
          simp [Option.map_map, Function.comp_def, String.toList_push]
        · simp only [hd, ↓reduceIte]
          rw [singleQuoted?.eq_2 _ (fun _ e => hd (List.cons.inj e).1)]
          simp [next?_some.mp h']
      · rename_i h'
        rw [next?_none.mp h', singleQuoted?.eq_2 _ (by simp)]
        simp [next?_none.mp h']
    · simp only [hc, ↓reduceIte]
      rw [singleQuoted?.eq_3 _ _ (fun _ e _ => hc e) hc]
      by_cases hj : jsonChar c = true
      · rw [ite_eq_left hj, ite_eq_left hj]
        have hlt : p < q := lt_of_next? h
        rw [singleAt_rest q (acc.push c)]
        simp [Option.map_map, Function.comp_def, String.toList_push]
      · rw [ite_eq_right hj, ite_eq_right hj]
        rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl
termination_by p
decreasing_by all_goals assumption

/-- The two hexadecimal digits of `\x`, as the character they give. -/
def hexTwo? : List Char → Option Char
  | [a, b] =>
    match Rfc8259.hexValue? a, Rfc8259.hexValue? b with
    | some x, some y => some (Char.ofNat (x * 16 + y))
    | _, _ => none
  | _ => none

/-- The eight hexadecimal digits of `\U`, as the character they give. -/
def hexEight? : List Char → Option Char
  | [a, b, c, d, e, f, g, h] =>
    match Rfc8259.hex4? a b c d, Rfc8259.hex4? e f g h with
    | some x, some y =>
      if x * 0x10000 + y < 0xD800 ∨ (0xE000 ≤ x * 0x10000 + y ∧ x * 0x10000 + y ≤ 0x10FFFF) then
        some (Char.ofNat (x * 0x10000 + y))
      else none
    | _, _ => none
  | _ => none

/-- The four hexadecimal digits of `\u`, as a code unit. -/
def hexFour? : List Char → Option Nat
  | [a, b, c, d] => Rfc8259.hex4? a b c d
  | _ => none

/-- The character of the surrogate pair whose high surrogate is `u`, from the low one's `\u` at `r`. -/
def lowAt? (u : Nat) (r : s.Pos) : Option (Char × s.Pos) :=
  match matchAt? r ['\\', 'u'] with
  | some r' =>
    match takeAt r' 4 with
    | some (ds, w) =>
      match hexFour? ds with
      | some l =>
        if 0xDC00 ≤ l ∧ l < 0xE000 then some (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)), w)
        else none
      | none => none
    | none => none
  | none => none

/-- The character that the escape after a backslash at `q` stands for, and the position after the escape. -/
def escAt? (q : s.Pos) : Option (Char × s.Pos) :=
  match next? q with
  | some (e, q') =>
    if e = 'x' then
      match takeAt q' 2 with
      | some (ds, r) => (hexTwo? ds).map (·, r)
      | none => none
    else if e = 'u' then
      match takeAt q' 4 with
      | some (ds, r) =>
        match hexFour? ds with
        | some u =>
          if u < 0xD800 ∨ 0xE000 ≤ u then some (Char.ofNat u, r)
          else if u < 0xDC00 then lowAt? u r
          else none
        | none => none
      | none => none
    else if e = 'U' then
      match takeAt q' 8 with
      | some (ds, r) => (hexEight? ds).map (·, r)
      | none => none
    else (escape? e).map (·, q')
  | none => none

theorem takeAt_two {p q : s.Pos} {ds : List Char} (h : takeAt p 2 = some (ds, q)) :
    ∃ a b, ds = [a, b] ∧ p.rest = a :: b :: q.rest := by
  obtain ⟨hl, hr⟩ := takeAt_some.mp h
  match ds, hl with
  | [a, b], _ => exact ⟨a, b, rfl, hr⟩

theorem takeAt_four {p q : s.Pos} {ds : List Char} (h : takeAt p 4 = some (ds, q)) :
    ∃ a b c d, ds = [a, b, c, d] ∧ p.rest = a :: b :: c :: d :: q.rest := by
  obtain ⟨hl, hr⟩ := takeAt_some.mp h
  match ds, hl with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl, hr⟩

theorem takeAt_eight {p q : s.Pos} {ds : List Char} (h : takeAt p 8 = some (ds, q)) :
    ∃ a b c d e f g i, ds = [a, b, c, d, e, f, g, i] ∧ p.rest = a :: b :: c :: d :: e :: f :: g :: i :: q.rest := by
  obtain ⟨hl, hr⟩ := takeAt_some.mp h
  match ds, hl with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨a, b, c, d, e, f, g, i, rfl, hr⟩

theorem takeAt_short {p : s.Pos} {k : Nat} (h : takeAt p k = none) {l t : List Char} (hl : l.length = k)
    (e : p.rest = l ++ t) : False := by
  have := takeAt_none.mp h
  rw [e, List.length_append] at this
  omega

/-- A high surrogate `u`'s pair, with the escape of its low surrogate at `r`, as `doubleQuoted?` reads it. -/
theorem lowAt?_cons (u : Nat) (r : s.Pos) :
    (match r.rest with
      | '\\' :: 'u' :: e :: f :: g :: h :: r' =>
        match Rfc8259.hex4? e f g h with
        | some l =>
          if 0xDC00 ≤ l ∧ l < 0xE000 then
            consText (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00))) (doubleQuoted? r')
          else none
        | none => none
      | _ => none) =
    match lowAt? u r with
    | some (c, w) => consText c (doubleQuoted? w.rest)
    | none => none := by
  cases hm : matchAt? r ['\\', 'u'] with
  | none =>
    simp only [lowAt?, hm]
    split
    · rename_i e f g h r' e1
      exact absurd e1 (matchAt?_none.mp hm (e :: f :: g :: h :: r'))
    · rfl
  | some r' =>
    have e1 := matchAt?_some.mp hm
    cases ht : takeAt r' 4 with
    | none =>
      simp only [lowAt?, hm, ht]
      split
      · rename_i e f g h r'' e2
        rw [e1] at e2
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e2
        exact (takeAt_short ht (l := [e, f, g, h]) (t := r'') rfl e2).elim
      · rfl
    | some y =>
      obtain ⟨ds, w⟩ := y
      obtain ⟨a, b, c, d, rfl, e2⟩ := takeAt_four ht
      simp only [lowAt?, hm, ht, hexFour?]
      split
      · rename_i e f g h r'' e3
        rw [e1, e2] at e3
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e3
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e3
        cases Rfc8259.hex4? a b c d with
        | none => rfl
        | some l =>
          dsimp only
          split <;> rfl
      · rename_i e3
        rw [e1, e2] at e3
        exact (e3 a b c d w.rest rfl).elim

theorem doubleQuoted?_escape (q : s.Pos) :
    doubleQuoted? ('\\' :: q.rest) =
      match escAt? q with
      | some (c, r) => consText c (doubleQuoted? r.rest)
      | none => none := by
  cases hn : next? q with
  | none =>
    simp only [escAt?, hn]
    rw [next?_none.mp hn, doubleQuoted?.eq_6 _ _ (by simp) (by simp) (by simp) (by simp) (by simp)]
    rfl
  | some x =>
    obtain ⟨e, q'⟩ := x
    rw [next?_some.mp hn]
    by_cases hx : e = 'x'
    · subst hx
      cases ht : takeAt q' 2 with
      | none =>
        simp only [escAt?, hn, ht, ↓reduceIte]
        rw [doubleQuoted?.eq_5 _ _ (fun a b r _ e => takeAt_short ht (l := [a, b]) rfl e) (by simp) (by simp)]
        rfl
      | some y =>
        obtain ⟨ds, r⟩ := y
        obtain ⟨a, b, rfl, e2⟩ := takeAt_two ht
        simp only [escAt?, hn, ht, ↓reduceIte, hexTwo?]
        rw [e2, doubleQuoted?.eq_2]
        cases Rfc8259.hexValue? a <;> cases Rfc8259.hexValue? b <;> rfl
    · by_cases hu : e = 'u'
      · subst hu
        cases ht : takeAt q' 4 with
        | none =>
          simp only [escAt?, hn, ht, hx, ↓reduceIte]
          rw [doubleQuoted?.eq_5 _ _ (by simp) (fun a b c d r _ e => takeAt_short ht (l := [a, b, c, d]) rfl e)
            (by simp)]
          rfl
        | some y =>
          obtain ⟨ds, r⟩ := y
          obtain ⟨a, b, c, d, rfl, e2⟩ := takeAt_four ht
          simp only [escAt?, hn, ht, hx, ↓reduceIte, hexFour?]
          rw [e2, doubleQuoted?.eq_3]
          cases Rfc8259.hex4? a b c d with
          | none => rfl
          | some u =>
            dsimp only
            by_cases h1 : u < 55296 ∨ 57344 ≤ u
            · rw [ite_eq_left h1, ite_eq_left h1]
            · rw [ite_eq_right h1, ite_eq_right h1]
              by_cases h2 : u < 56320
              · rw [ite_eq_left h2, ite_eq_left h2]
                exact lowAt?_cons u r
              · rw [ite_eq_right h2, ite_eq_right h2]
      · by_cases hU : e = 'U'
        · subst hU
          cases ht : takeAt q' 8 with
          | none =>
            simp only [escAt?, hn, ht, hx, hu, ↓reduceIte]
            rw [doubleQuoted?.eq_5 _ _ (by simp) (by simp)
              (fun a b c d e f g i r _ e' => takeAt_short ht (l := [a, b, c, d, e, f, g, i]) rfl e')]
            rfl
          | some y =>
            obtain ⟨ds, r⟩ := y
            obtain ⟨a, b, c, d, f, g, i, j, rfl, e2⟩ := takeAt_eight ht
            simp only [escAt?, hn, ht, hx, hu, ↓reduceIte, hexEight?]
            rw [e2, doubleQuoted?.eq_4]
            cases Rfc8259.hex4? a b c d <;> cases Rfc8259.hex4? f g i j
            all_goals try rfl
            dsimp only
            split <;> rfl
        · simp only [escAt?, hn, hx, hu, hU, ↓reduceIte]
          rw [doubleQuoted?.eq_5 _ _ (fun _ _ _ e _ => hx e) (fun _ _ _ _ _ e _ => hu e)
            (fun _ _ _ _ _ _ _ _ _ e _ => hU e)]
          cases escape? e <;> rfl

theorem lt_of_lowAt? {u : Nat} {r w : s.Pos} {c : Char} (h : lowAt? u r = some (c, w)) : r < w := by
  unfold lowAt? at h
  cases hm : matchAt? r ['\\', 'u'] with
  | none => rw [hm] at h; cases h
  | some r' =>
    rw [hm] at h
    dsimp only at h
    cases ht : takeAt r' 4 with
    | none => rw [ht] at h; cases h
    | some y =>
      obtain ⟨ds, w'⟩ := y
      rw [ht] at h
      dsimp only at h
      cases hf : hexFour? ds with
      | none => rw [hf] at h; cases h
      | some l =>
        rw [hf] at h
        dsimp only at h
        by_cases c1 : 0xDC00 ≤ l ∧ l < 0xE000
        · rw [ite_eq_left c1] at h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact Std.lt_of_lt_of_le (lt_of_matchAt? hm (by simp)) (le_of_takeAt ht)
        · rw [ite_eq_right c1] at h
          cases h

theorem lt_of_escAt? {q r : s.Pos} {c : Char} (h : escAt? q = some (c, r)) : q < r := by
  unfold escAt? at h
  cases hn : next? q with
  | none => rw [hn] at h; cases h
  | some x =>
    obtain ⟨e, q'⟩ := x
    rw [hn] at h
    have h1 := lt_of_next? hn
    dsimp only at h
    by_cases hx : e = 'x'
    · rw [ite_eq_left hx] at h
      cases ht : takeAt q' 2 with
      | none => rw [ht] at h; cases h
      | some y =>
        obtain ⟨ds, r'⟩ := y
        rw [ht] at h
        dsimp only at h
        obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact Std.lt_of_lt_of_le h1 (le_of_takeAt ht)
    · rw [ite_eq_right hx] at h
      by_cases hu : e = 'u'
      · rw [ite_eq_left hu] at h
        cases ht : takeAt q' 4 with
        | none => rw [ht] at h; cases h
        | some y =>
          obtain ⟨ds, r'⟩ := y
          rw [ht] at h
          dsimp only at h
          have h2 := Std.lt_of_lt_of_le h1 (le_of_takeAt ht)
          cases hf : hexFour? ds with
          | none => rw [hf] at h; cases h
          | some u =>
            rw [hf] at h
            dsimp only at h
            by_cases c1 : u < 0xD800 ∨ 0xE000 ≤ u
            · rw [ite_eq_left c1] at h
              cases h
              exact h2
            · rw [ite_eq_right c1] at h
              by_cases c2 : u < 0xDC00
              · rw [ite_eq_left c2] at h
                exact Std.lt_trans h2 (lt_of_lowAt? h)
              · rw [ite_eq_right c2] at h
                cases h
      · rw [ite_eq_right hu] at h
        by_cases hU : e = 'U'
        · rw [ite_eq_left hU] at h
          cases ht : takeAt q' 8 with
          | none => rw [ht] at h; cases h
          | some y =>
            obtain ⟨ds, r'⟩ := y
            rw [ht] at h
            dsimp only at h
            obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp h
            cases he
            exact Std.lt_of_lt_of_le h1 (le_of_takeAt ht)
        · rw [ite_eq_right hU] at h
          obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp h
          cases he
          exact h1

/-- `doubleQuoted?` at `p`, after the text `acc`. -/
def doubleAt (p : s.Pos) (acc : String) : Option (String × s.Pos) :=
  match _h : next? p with
  | some (c, q) =>
    if c = '"' then some (acc, q)
    else if c = '\\' then
      match _h' : escAt? q with
      | some (e, r) => doubleAt r (acc.push e)
      | none => none
    else if jsonChar c then doubleAt q (acc.push c)
    else none
  | none => none
termination_by p
decreasing_by
  · exact Std.lt_trans (lt_of_next? _h) (lt_of_escAt? _h')
  · exact lt_of_next? _h

theorem doubleAt_rest (p : s.Pos) (acc : String) :
    (doubleAt p acc).map (fun x => (x.1.toList, x.2.rest)) =
      (doubleQuoted? p.rest).map (fun x => (acc.toList ++ x.1, x.2)) := by
  rw [doubleAt]
  split
  · rename_i c q h
    rw [next?_some.mp h]
    by_cases hq : c = '"'
    · subst hq
      simp [doubleQuoted?.eq_1]
    · rw [ite_eq_right hq]
      by_cases hb : c = '\\'
      · subst hb
        rw [ite_eq_left rfl, doubleQuoted?_escape q]
        split
        · rename_i e r h'
          have hlt : p < r := Std.lt_trans (lt_of_next? h) (lt_of_escAt? h')
          rw [h']
          dsimp only
          rw [doubleAt_rest r (acc.push e), consText_push]
        · rename_i h'
          rw [h']
          rfl
      · rw [ite_eq_right hb, doubleQuoted?.eq_6 _ _ hq (fun _ _ _ e _ => hb e) (fun _ _ _ _ _ e _ => hb e)
          (fun _ _ _ _ _ _ _ _ _ e _ => hb e) (fun _ _ e _ => hb e)]
        have hj : (jsonChar c && c != '\\') = jsonChar c := by simp [hb]
        rw [hj]
        by_cases hc : jsonChar c = true
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hlt : p < q := lt_of_next? h
          rw [doubleAt_rest q (acc.push c), consText_push]
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl
termination_by p
decreasing_by all_goals assumption

/-- `quoted?` at `p`. -/
def quotedAt? (p : s.Pos) : Option (String × s.Pos) :=
  match next? p with
  | some (c, q) => if c = '\'' then singleAt q "" else if c = '"' then doubleAt q "" else none
  | none => none

theorem quotedAt?_rest (p : s.Pos) :
    (quotedAt? p).map (fun x => (x.1.toList, x.2.rest)) = quoted? p.rest := by
  unfold quotedAt?
  split
  · rename_i c q h
    rw [next?_some.mp h]
    by_cases h1 : c = '\''
    · subst h1
      rw [ite_eq_left rfl, singleAt_rest]
      simp [quoted?]
    · rw [ite_eq_right h1]
      by_cases h2 : c = '"'
      · subst h2
        rw [ite_eq_left rfl, doubleAt_rest]
        simp [quoted?]
      · rw [ite_eq_right h2, quoted?.eq_3 _ (fun _ e => h1 (List.cons.inj e).1) (fun _ e => h2 (List.cons.inj e).1)]
        rfl
  · rename_i h
    rw [next?_none.mp h]
    rfl

theorem quotedAt?_some {p r : s.Pos} {t : String} (h : quotedAt? p = some (t, r)) :
    quoted? p.rest = some (t.toList, r.rest) := by
  rw [← quotedAt?_rest, h]
  rfl

theorem quotedAt?_none {p : s.Pos} (h : quotedAt? p = none) : quoted? p.rest = none := by
  rw [← quotedAt?_rest, h]
  rfl

theorem lt_of_quotedAt? {p r : s.Pos} {t : String} (h : quotedAt? p = some (t, r)) : p < r := by
  rw [lt_iff_length]
  exact quoted?_length (quotedAt?_some h)

/-! ### Plain scalars -/

/-- `plainFirst inFlow` at `p`. -/
def plainFirstAt (inFlow : Bool) (p : s.Pos) : Bool :=
  match next? p with
  | some (c, q) => (nsChar c && !indicator c) || ((c == '?' || c == ':' || c == '-') && anyAt (plainSafe inFlow) q)
  | none => false

theorem plainFirstAt_eq (inFlow : Bool) (p : s.Pos) : plainFirstAt inFlow p = plainFirst inFlow p.rest := by
  unfold plainFirstAt
  split
  · rename_i c q h
    rw [next?_some.mp h, plainFirst, anyAt_rest]
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- Where `plainRest inFlow` at `p` stops. -/
def plainEndAt (inFlow : Bool) (p : s.Pos) : s.Pos :=
  match _h : next? (dropWhileAt white p) with
  | some (c, u) =>
    if (plainSafe inFlow c && c != ':' && c != '#') || (c == '#' && !anyAt white p) ||
        (c == ':' && anyAt (plainSafe inFlow) u) then plainEndAt inFlow u
    else p
  | none => p
termination_by p
decreasing_by exact Std.lt_of_le_of_lt (le_dropWhileAt white p) (lt_of_next? _h)

theorem plainEndAt_rest (inFlow : Bool) (p : s.Pos) :
    (plainEndAt inFlow p).rest = (plainRest inFlow p.rest).2 := by
  rw [plainEndAt]
  split
  · rename_i c u h
    have e : p.rest.dropWhile white = c :: u.rest := by rw [← dropWhileAt_rest]; exact next?_some.mp h
    rw [plainRest_cons e]
    have hc : ((plainSafe inFlow c && c != ':' && c != '#') || (c == '#' && !anyAt white p) ||
        (c == ':' && anyAt (plainSafe inFlow) u)) = plainGoes inFlow p.rest c u.rest := by
      simp only [plainGoes, anyAt_rest]
    rw [hc]
    by_cases hg : plainGoes inFlow p.rest c u.rest = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hlt : p < u := Std.lt_of_le_of_lt (le_dropWhileAt white p) (lt_of_next? h)
      exact plainEndAt_rest inFlow u
    · rw [ite_eq_right hg, ite_eq_right hg]
  · rename_i h
    have e : p.rest.dropWhile white = [] := by rw [← dropWhileAt_rest]; exact next?_none.mp h
    rw [plainRest_nil e]
termination_by p
decreasing_by assumption

theorem le_plainEndAt (inFlow : Bool) (p : s.Pos) : p ≤ plainEndAt inFlow p := by
  rw [le_iff_length, plainEndAt_rest]
  have h := congrArg List.length (plainRest_append inFlow p.rest)
  rw [List.length_append] at h
  omega

/-- The text from `a` to `b`, empty when `b` is before `a`. -/
def textBetween (a b : s.Pos) : String := if h : a ≤ b then (s.slice a b h).copy else ""

theorem rest_textBetween {a b : s.Pos} (h : a ≤ b) : a.rest = (textBetween a b).toList ++ b.rest := by
  rw [textBetween, dite_eq_left h]
  exact rest_append h

/-- Where `plain? inFlow` at `p` stops: the position after the plain scalar there, if there is one. -/
def plainSpanAt? (inFlow : Bool) (p : s.Pos) : Option s.Pos :=
  if plainFirstAt inFlow p then
    match next? p with
    | some (_, q) => some (plainEndAt inFlow q)
    | none => none
  else none

theorem plainSpanAt?_rest (inFlow : Bool) (p : s.Pos) :
    (plainSpanAt? inFlow p).map (fun r => ((textBetween p r).toList, r.rest)) = plain? inFlow p.rest := by
  unfold plainSpanAt?
  rw [plainFirstAt_eq]
  split
  · rename_i hf
    split
    · rename_i c q h
      have e := next?_some.mp h
      have hle : p ≤ plainEndAt inFlow q := Std.le_trans (Std.le_of_lt (lt_of_next? h)) (le_plainEndAt inFlow q)
      have h1 := rest_textBetween hle
      rw [e] at hf h1 ⊢
      rw [plain?.eq_1, ite_eq_left hf]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, plainEndAt_rest inFlow q⟩
      rw [plainEndAt_rest] at h1
      have h2 := plainRest_append inFlow q.rest
      have h3 : (c :: (plainRest inFlow q.rest).1) ++ (plainRest inFlow q.rest).2 =
          (textBetween p (plainEndAt inFlow q)).toList ++ (plainRest inFlow q.rest).2 := by
        rw [List.cons_append, ← h2]
        exact h1
      exact (List.append_cancel_right h3).symm
    · rename_i h
      rw [next?_none.mp h] at hf
      cases hf
  · rename_i hf
    cases e : p.rest with
    | nil => rfl
    | cons c t =>
      rw [e] at hf
      rw [plain?.eq_1, ite_eq_right hf]
      rfl

theorem plainSpanAt?_some {inFlow : Bool} {p r : s.Pos} (h : plainSpanAt? inFlow p = some r) :
    plain? inFlow p.rest = some ((textBetween p r).toList, r.rest) := by
  rw [← plainSpanAt?_rest, h]
  rfl

theorem plainSpanAt?_none {inFlow : Bool} {p : s.Pos} (h : plainSpanAt? inFlow p = none) :
    plain? inFlow p.rest = none := by
  rw [← plainSpanAt?_rest, h]
  rfl

theorem lt_of_plainSpanAt? {inFlow : Bool} {p r : s.Pos} (h : plainSpanAt? inFlow p = some r) : p < r := by
  rw [lt_iff_length]
  exact plain?_length (plainSpanAt?_some h)

/-- `plain? inFlow` at `p`: its text and where it stops. -/
def plainAt? (inFlow : Bool) (p : s.Pos) : Option (String × s.Pos) :=
  (plainSpanAt? inFlow p).map fun r => (textBetween p r, r)

theorem plainAt?_rest (inFlow : Bool) (p : s.Pos) :
    (plainAt? inFlow p).map (fun x => (x.1.toList, x.2.rest)) = plain? inFlow p.rest := by
  rw [plainAt?, Option.map_map, ← plainSpanAt?_rest]
  rfl

theorem plainAt?_some {inFlow : Bool} {p r : s.Pos} {t : String} (h : plainAt? inFlow p = some (t, r)) :
    plain? inFlow p.rest = some (t.toList, r.rest) := by
  rw [← plainAt?_rest, h]
  rfl

theorem plainAt?_none {inFlow : Bool} {p : s.Pos} (h : plainAt? inFlow p = none) : plain? inFlow p.rest = none := by
  rw [← plainAt?_rest, h]
  rfl

theorem lt_of_plainAt? {inFlow : Bool} {p r : s.Pos} {t : String} (h : plainAt? inFlow p = some (t, r)) : p < r := by
  rw [lt_iff_length]
  exact plain?_length (plainAt?_some h)

/-! ### Resolving plain scalars -/

/-- Whether `c` is a character of a number of the core schema in base 10. -/
def numeric (c : Char) : Bool := c.isDigit || c == '+' || c == '-' || c == '.' || c == 'e' || c == 'E'

theorem sign_all (t : List Char) : t.all numeric = (sign t).2.all numeric := by
  unfold sign
  split <;> simp [numeric]

theorem exponent?_all {r : List Char} {x : Option Int} (h : exponent? r = some x) : r.all numeric = true := by
  unfold exponent? at h
  split at h
  · rfl
  · rename_i e r'
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨he, -⟩, hd⟩ := hc
      have he' : numeric e = true := by
        simp only [Bool.or_eq_true, beq_iff_eq] at he
        rcases he with rfl | rfl <;> rfl
      rw [List.all_cons, he', Bool.true_and, sign_all]
      exact List.all_eq_true.mpr fun c hc => by
        have := List.all_eq_true.mp hd c hc
        simp [numeric, this]
    · cases h

theorem drop_takeWhile (f : Char → Bool) (l : List Char) : l.drop (l.takeWhile f).length = l.dropWhile f := by
  have h := List.takeWhile_append_dropWhile (p := f) (l := l)
  calc l.drop (l.takeWhile f).length
      = (l.takeWhile f ++ l.dropWhile f).drop (l.takeWhile f).length := by rw [h]
    _ = l.dropWhile f := List.drop_left

theorem digits_all (l : List Char) : (l.takeWhile Char.isDigit).all numeric = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp (List.all_takeWhile (p := Char.isDigit) (l := l)) c hc
    simp [numeric, this]

theorem all_split (f : Char → Bool) (l : List Char) :
    l.all numeric = ((l.takeWhile f).all numeric && (l.dropWhile f).all numeric) := by
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := f) (l := l)]
  rw [List.all_append]

/-- A number of the core schema in base 10 has only the characters of one. -/
theorem decimal?_all {t : List Char} {v : Value} (h : decimal? t = some v) : t.all numeric = true := by
  unfold decimal? at h
  dsimp only at h
  rw [sign_all, all_split Char.isDigit, digits_all, Bool.true_and, ← drop_takeWhile]
  split at h
  next r e =>
    rw [e]
    split at h
    · cases h
    · obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h
      rw [List.all_cons, all_split Char.isDigit r, digits_all, ← drop_takeWhile, exponent?_all hx]
      rfl
  next r _ =>
    split at h
    · cases h
    · obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h
      exact exponent?_all hx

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

/-- `exponent?` at `p`: the exponent that the text from `p` on is, if it is one. -/
def exponentAt? (p : s.Pos) : Option (Option Int) :=
  match next? p with
  | some (e, r) =>
    if e == 'e' || e == 'E' then
      if (signAt r).2 = s.endPos then none
      else
        (pushAllAt? Char.isDigit DigitAcc.digitValue 10 (signAt r).2 .empty).map fun a =>
          some (if (signAt r).1 then -(a.value 10 : Int) else a.value 10)
    else none
  | none => some none

theorem exponentAt?_eq (p : s.Pos) : exponentAt? p = exponent? p.rest := by
  unfold exponentAt?
  split
  · rename_i e r h
    rw [next?_some.mp h, exponent?]
    by_cases he : (e == 'e' || e == 'E') = true
    · rw [ite_eq_left he]
      by_cases hq : (signAt r).2 = s.endPos
      · have : (sign r.rest).2 = [] := by rw [← signAt_snd, hq, rest_endPos]
        simp [hq, this]
      · have : (sign r.rest).2.isEmpty = false := by
          rw [← signAt_snd]
          cases e' : (signAt r).2.rest with
          | nil => exact absurd (rest_eq_nil.mp e') hq
          | cons => rfl
        rw [ite_eq_right hq, pushAllAt?_eq, signAt_snd, signAt_fst]
        by_cases hd : (sign r.rest).2.all Char.isDigit = true
        · simp only [hd, ite_true, Option.map_some, he, this, Bool.not_false, Bool.and_true]
          rw [← DigitAcc.ofDigits, DigitAcc.value_digits]
        · simp [hd, he, this]
    · simp [he]
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- Whether `c` is a digit in base `base`, 16 or less. -/
@[inline] def isDigitIn (base : Nat) (c : Char) : Bool := (Rfc8259.hexValue? c).any (· < base)

theorem foldlM_digitsIn (base : Nat) (ds : List Char) (x : Nat) :
    ds.foldlM (fun n c => (Rfc8259.hexValue? c).bind fun d => if d < base then some (n * base + d) else none) x =
      if ds.all (isDigitIn base) then some (ds.foldl (fun n c => n * base + DigitAcc.hexValue c) x) else none := by
  induction ds generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldlM_cons, List.all_cons, List.foldl_cons]
    cases hc : Rfc8259.hexValue? c with
    | none => simp [isDigitIn, hc]
    | some d =>
      by_cases hd : d < base
      · simp [isDigitIn, hc, hd, ih, DigitAcc.hexValue]
      · simp [isDigitIn, hc, hd]

/-- `digitsIn base` at `p`: the digits from `p` to the end of the text, pushed, if they are all digits in `base`. -/
@[inline] def digitsInAt (base : Nat) (p : s.Pos) : Option DigitAcc :=
  pushAllAt? (isDigitIn base) DigitAcc.hexValue base p .empty

theorem digitsInAt_eq (base : Nat) (p : s.Pos) : (digitsInAt base p).map (·.value base) = digitsIn base p.rest := by
  rw [digitsInAt, pushAllAt?_eq, digitsIn, foldlM_digitsIn]
  by_cases h : p.rest.all (isDigitIn base) = true <;> simp [h, DigitAcc.value_foldl, DigitAcc.value_empty]

/-- `based?` at `p`. -/
def basedAt? (p : s.Pos) : Option Value :=
  match matchAt? p ['0', 'o'] with
  | some q => if q = s.endPos then none else (digitsInAt 8 q).map fun a => .integer (a.value 8)
  | none =>
    match matchAt? p ['0', 'x'] with
    | some q => if q = s.endPos then none else (digitsInAt 16 q).map fun a => .integer (a.value 16)
    | none => none

theorem basedAt?_eq (p : s.Pos) : basedAt? p = based? p.rest := by
  have hd : ∀ (base : Nat) (q : s.Pos) (d : Char) (ds : List Char), q.rest = d :: ds →
      (digitsInAt base q).map (fun a => Value.integer (a.value base)) =
        (do let a ← digitsIn base (d :: ds); pure (a : Int)).map fun n => .integer n := by
    intro base q d ds e
    rw [← e, ← digitsInAt_eq]
    cases digitsInAt base q <;> rfl
  unfold basedAt?
  split
  · rename_i q hq
    rw [matchAt?_some.mp hq]
    split
    · rename_i h
      rw [h, rest_endPos]
      rfl
    · rename_i h
      cases e : q.rest with
      | nil => exact absurd (rest_eq_nil.mp e) h
      | cons d ds => rw [hd 8 q d ds e]; rfl
  · rename_i ho
    split
    · rename_i q hq
      rw [matchAt?_some.mp hq]
      split
      · rename_i h
        rw [h, rest_endPos]
        rfl
      · rename_i h
        cases e : q.rest with
        | nil => exact absurd (rest_eq_nil.mp e) h
        | cons d ds => rw [hd 16 q d ds e]; rfl
    · rename_i hx
      rw [based?.eq_3]
      · intro d ds e
        exact matchAt?_none.mp ho (d :: ds) e
      · intro d ds e
        exact matchAt?_none.mp hx (d :: ds) e

/-- `decimal?` at `p`: the number in base 10 that the text from `p` on is, if it is one. -/
def decimalAt? (p : s.Pos) : Option Value :=
  let w := pushWhileAt Char.isDigit DigitAcc.digitValue 10 (signAt p).2 .empty
  match next? w.2 with
  | some (c, u) =>
    if c = '.' then
      let f := pushWhileAt Char.isDigit DigitAcc.digitValue 10 u w.1
      if f.1.count = 0 then none
      else (exponentAt? f.2).map (numberOfAcc (signAt p).1 f.1 (some (f.1.count - w.1.count)))
    else if w.1.count = 0 then none else (exponentAt? w.2).map (numberOfAcc (signAt p).1 w.1 none)
  | none => if w.1.count = 0 then none else (exponentAt? w.2).map (numberOfAcc (signAt p).1 w.1 none)

theorem decimalAt?_eq (p : s.Pos) : decimalAt? p = decimal? p.rest := by
  have hq : (dropWhileAt Char.isDigit (signAt p).2).rest =
      (sign p.rest).2.drop ((sign p.rest).2.takeWhile Char.isDigit).length := by
    rw [dropWhileAt_rest, signAt_snd, drop_takeWhile]
  have hn : ∀ whole, numberOfAcc (sign p.rest).1 (DigitAcc.ofDigits whole) none =
      Rfc8259.numberOf (sign p.rest).1 whole none :=
    fun whole => funext fun e => by simpa using numberOf_acc (sign p.rest).1 whole none e
  have hf : ∀ whole fraction, numberOfAcc (sign p.rest).1 (DigitAcc.ofDigits (whole ++ fraction))
      (some fraction.length) = Rfc8259.numberOf (sign p.rest).1 whole (some fraction) :=
    fun whole fraction => funext fun e => numberOf_acc (sign p.rest).1 whole (some fraction) e
  rw [decimal?]
  dsimp only
  split
  · rename_i r ht
    rw [ht] at hq
    obtain ⟨u, hu, rfl⟩ := next?_of_rest hq
    unfold decimalAt?
    simp only [pushWhileAt_eq, hu, ↓reduceIte, signAt_snd, signAt_fst, ← DigitAcc.ofDigits.eq_1,
      ← DigitAcc.ofDigits_append, DigitAcc.count_ofDigits, exponentAt?_eq, dropWhileAt_rest, ← drop_takeWhile,
      List.length_append, Nat.add_sub_cancel_left, hf, Nat.add_eq_zero_iff, List.length_eq_zero_iff,
      Bool.and_eq_true, List.isEmpty_iff]
  · rename_i r ht
    unfold decimalAt?
    simp only [pushWhileAt_eq, signAt_snd, signAt_fst, ← DigitAcc.ofDigits.eq_1, DigitAcc.count_ofDigits, hn,
      exponentAt?_eq, hq, List.length_eq_zero_iff, List.isEmpty_iff]
    split
    · rename_i c u hu
      have hc : c ≠ '.' := fun e => ht u.rest (by rw [← hq, next?_some.mp hu, e])
      simp only [hc, ↓reduceIte]
    · rfl

/-- Whether a plain scalar that starts with `c` may resolve to something other than a string: `c` starts a null, a
boolean, a number, an infinity or a not-a-number. -/
def resolvable (c : Char) : Bool :=
  c.isDigit || c == '~' || c == 'n' || c == 'N' || c == 't' || c == 'T' || c == 'f' || c == 'F' || c == '+' ||
    c == '-' || c == '.'

/-- Whether the text `t` of a plain scalar resolves to itself, as a string, told without the list of its characters:
it starts with a character that starts no other value, or it has more than five characters, does not start with `0o`
or `0x`, and has a character that no number in base 10 has. -/
def stringAt (t : String) : Bool :=
  (match next? t.toSlice.startPos with
    | some (c, _) => !resolvable c
    | none => false) ||
  (decide (5 < t.length) && (matchAt? t.toSlice.startPos ['0', 'o']).isNone &&
    (matchAt? t.toSlice.startPos ['0', 'x']).isNone && !t.all numeric)

/-- `resolve`, of the text `t`, which needs the list of its characters only when it may not be a string and has at most
five characters: a longer one it reads at its positions, a number's digits into a `DigitAcc`. -/
def resolveS (t : String) : Option Value :=
  if stringAt t then some (.string t)
  else if t.length ≤ 5 then resolve t.toList
  else some (((basedAt? t.toSlice.startPos).or (decimalAt? t.toSlice.startPos)).getD (.string t))

theorem contains_long {n : Nat} {k : List Char} {L : List (List Char)} (hL : ∀ m ∈ L, m.length ≤ n)
    (hk : n < k.length) : L.contains k = false := by
  cases e : L.contains k with
  | false => rfl
  | true =>
    have := hL k (List.contains_iff_mem.mp e)
    omega

/-- A text of more than five characters is no null, boolean, infinity or not-a-number. -/
theorem resolve_long {t : List Char} (h : 5 < t.length) :
    resolve t = some (((based? t).or (decimal? t)).getD (.string (String.ofList t))) := by
  have hs : (sign t).2.length + 1 ≥ t.length := by
    unfold sign
    split <;> simp
  unfold resolve special
  rw [contains_long (n := 5) (by simp) h, contains_long (n := 5) (by simp) h,
    contains_long (n := 5) (by simp) h, contains_long (n := 4) (by simp) (by omega),
    contains_long (n := 5) (by simp) h]
  simp

theorem resolve_head {c : Char} {r : List Char} (h : resolvable c = false) :
    resolve (c :: r) = some (.string (String.ofList (c :: r))) := by
  simp only [resolvable, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hs : sign (c :: r) = (false, c :: r) := by
    rw [sign.eq_3 _ (fun r' e => h9 (List.cons.inj e).1) (fun r' e => h8 (List.cons.inj e).1)]
  have hb : based? (c :: r) = none := by
    rw [based?.eq_3]
    · intro d ds e; cases e; exact absurd hd (by decide)
    · intro d ds e; cases e; exact absurd hd (by decide)
  have hdec : decimal? (c :: r) = none := by
    unfold decimal?
    simp only [hs, List.takeWhile_cons, hd, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.drop_zero]
    split
    · rename_i r' e
      exact absurd (List.cons.inj e).1 h10
    · rfl
  unfold resolve special
  simp [hs, hb, hdec, h1, h2, h3, h4, h5, h6, h7, h10]

theorem resolveS_eq (t : String) : resolveS t = resolve t.toList := by
  unfold resolveS
  split
  · rename_i h
    rw [stringAt, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hn : next? t.toSlice.startPos with
      | none => rw [hn] at h; cases h
      | some x =>
        obtain ⟨c, q⟩ := x
        rw [hn] at h
        dsimp only at h
        simp only [Bool.not_eq_true'] at h
        have e := next?_some.mp hn
        rw [rest_toSlice] at e
        rw [e, resolve_head h, ← e, String.ofList_toList]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hl, ho⟩, hx⟩, hn⟩ := h
      rw [← String.length_toList] at hl
      rw [String.all_bool_eq] at hn
      have ho' : ∀ r, t.toList ≠ '0' :: 'o' :: r := fun r e =>
        matchAt?_none.mp (Option.isNone_iff_eq_none.mp ho) r (by rw [rest_toSlice, e]; rfl)
      have hx' : ∀ r, t.toList ≠ '0' :: 'x' :: r := fun r e =>
        matchAt?_none.mp (Option.isNone_iff_eq_none.mp hx) r (by rw [rest_toSlice, e]; rfl)
      have hb : based? t.toList = none := by
        unfold based?
        split
        · rename_i d ds e; exact absurd e (ho' _)
        · rename_i d ds e; exact absurd e (hx' _)
        · rfl
      have hd : decimal? t.toList = none := by
        cases e : decimal? t.toList with
        | none => rfl
        | some v => rw [decimal?_all e] at hn; cases hn
      rw [resolve_long hl, hb, hd, String.ofList_toList]
      rfl
  · split
    · rfl
    · rename_i hl
      rw [resolve_long (by rw [String.length_toList]; omega), basedAt?_eq, decimalAt?_eq, rest_toSlice,
        String.ofList_toList]

/-! ### Keys, markers and lines -/

/-- Whether `q`, no earlier than `p`, is at most `k` characters after it. -/
def withinAt (p q : s.Pos) : Nat → Bool
  | 0 => p == q
  | k + 1 =>
    p == q ||
      match next? p with
      | some (_, p') => withinAt p' q k
      | none => false

theorem eq_of_length {p q : s.Pos} (hpq : p ≤ q) (e : p.rest.length = q.rest.length) : p = q := by
  have h := rest_append hpq
  have := congrArg List.length h
  rw [List.length_append] at this
  have h0 : (s.slice p q hpq).copy.toList = [] := List.length_eq_zero_iff.mp (by omega)
  rw [h0, List.nil_append] at h
  exact rest_inj.mp h

theorem withinAt_iff {p q : s.Pos} (hpq : p ≤ q) (k : Nat) :
    withinAt p q k = true ↔ p.rest.length - q.rest.length ≤ k := by
  induction k generalizing p with
  | zero =>
    have hle := le_iff_length.mp hpq
    simp only [withinAt, beq_iff_eq]
    constructor
    · rintro rfl
      omega
    · intro h
      exact eq_of_length hpq (by omega)
  | succ k ih =>
    have hle := le_iff_length.mp hpq
    simp only [withinAt, Bool.or_eq_true, beq_iff_eq]
    by_cases e : p = q
    · subst e
      simp
    · simp only [e, false_or]
      have hlt : q.rest.length < p.rest.length := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (eq_of_length hpq h.symm) e
      cases hn : next? p with
      | none =>
        rw [next?_none.mp hn] at hlt
        simp at hlt
      | some x =>
        obtain ⟨c, p'⟩ := x
        have e1 := next?_some.mp hn
        have hp' : p' ≤ q := by
          rw [le_iff_length]
          have h := rest_append hpq
          rw [e1] at h
          cases hsl : (s.slice p q hpq).copy.toList with
          | nil =>
            rw [hsl, List.nil_append] at h
            exact absurd (rest_inj.mp (e1.trans h)) e
          | cons c' l' =>
            rw [hsl, List.cons_append] at h
            have := congrArg List.length (List.cons.inj h).2
            rw [List.length_append] at this
            omega
        have := le_iff_length.mp hp'
        dsimp only
        rw [ih hp', e1, List.length_cons]
        omega

/-- `marker` at `p`. -/
def markerAt (p : s.Pos) : Bool :=
  match takeAt p 3 with
  | some ([a, b, c], q) =>
    ((a == '-' && b == '-' && c == '-') || (a == '.' && b == '.' && c == '.')) &&
      allAt (fun c => white c || breakChar c) q
  | _ => false

theorem takeAt_three {p q : s.Pos} {ds : List Char} (h : takeAt p 3 = some (ds, q)) :
    ∃ a b c, ds = [a, b, c] ∧ p.rest = a :: b :: c :: q.rest := by
  obtain ⟨hl, hr⟩ := takeAt_some.mp h
  match ds, hl with
  | [a, b, c], _ => exact ⟨a, b, c, rfl, hr⟩

theorem markerAt_eq (p : s.Pos) : markerAt p = marker p.rest := by
  unfold markerAt
  cases ht : takeAt p 3 with
  | none =>
    rw [marker.eq_2 _ (fun a b c r e => takeAt_short ht (l := [a, b, c]) rfl e)]
  | some x =>
    obtain ⟨ds, q⟩ := x
    obtain ⟨a, b, c, rfl, e⟩ := takeAt_three ht
    rw [e, marker.eq_1]
    dsimp only
    rw [allAt_rest]

/-- `seqStart` at `p`. -/
def seqStartAt (p : s.Pos) : Bool :=
  match next? p with
  | some (c, q) => c == '-' && !anyAt nsChar q
  | none => false

theorem seqStartAt_eq (p : s.Pos) : seqStartAt p = seqStart p.rest := by
  unfold seqStartAt
  split
  · rename_i c q h
    rw [next?_some.mp h]
    by_cases hc : c = '-'
    · subst hc
      rw [seqStart.eq_1, anyAt_rest]
      rfl
    · rw [seqStart.eq_2 _ (fun _ e => hc (List.cons.inj e).1)]
      simp [hc]
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- `lineAt k` at `p`. -/
def lineAtAt (k : Nat) (p : s.Pos) : Option s.Pos :=
  if indentAt p = k ∧ anyAt nsChar (dropAt p k) then some (dropAt p k) else none

theorem lineAtAt_rest (k : Nat) (p : s.Pos) : (lineAtAt k p).map (·.rest) = lineAt k p.rest := by
  unfold lineAtAt lineAt
  rw [indentAt_eq, anyAt_rest, dropAt_rest]
  split <;> simp [dropAt_rest]

/-! ### Literal scalars -/

/-- `headerDigit` at `p`. -/
def headerDigitAt (p : s.Pos) : Option Nat × s.Pos :=
  match next? p with
  | some (c, q) => if '1' ≤ c ∧ c ≤ '9' then (some (c.toNat - 48), q) else (none, p)
  | none => (none, p)

theorem headerDigitAt_rest (p : s.Pos) :
    ((headerDigitAt p).1, (headerDigitAt p).2.rest) = headerDigit p.rest := by
  unfold headerDigitAt
  split
  · rename_i c q h
    rw [next?_some.mp h, headerDigit]
    split <;> simp [next?_some.mp h]
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- `headerChomping` at `p`. -/
def headerChompingAt (p : s.Pos) : Chomping × s.Pos :=
  match next? p with
  | some (c, q) => if c = '-' then (.strip, q) else if c = '+' then (.keep, q) else (.clip, p)
  | none => (.clip, p)

theorem headerChompingAt_rest (p : s.Pos) :
    ((headerChompingAt p).1, (headerChompingAt p).2.rest) = headerChomping p.rest := by
  unfold headerChompingAt
  split
  · rename_i c q h
    rw [next?_some.mp h]
    by_cases h1 : c = '-'
    · subst h1
      rfl
    · by_cases h2 : c = '+'
      · subst h2
        rfl
      · rw [ite_eq_right h1, ite_eq_right h2, headerChomping.eq_3 _ (fun _ e => h1 (List.cons.inj e).1)
          (fun _ e => h2 (List.cons.inj e).1), ← next?_some.mp h]
  · rename_i h
    rw [next?_none.mp h]
    rfl

/-- `header` at `p`. -/
def headerAt (p : s.Pos) : Option Nat × Chomping × s.Pos :=
  match headerDigitAt p with
  | (some m, r) => (some m, (headerChompingAt r).1, (headerChompingAt r).2)
  | (none, r) => ((headerDigitAt (headerChompingAt r).2).1, (headerChompingAt r).1,
      (headerDigitAt (headerChompingAt r).2).2)

theorem headerAt_rest (p : s.Pos) :
    ((headerAt p).1, (headerAt p).2.1, (headerAt p).2.2.rest) = header p.rest := by
  rw [header_eq, ← headerDigitAt_rest]
  unfold headerAt
  cases headerDigitAt p with
  | mk m r =>
    cases m with
    | some m =>
      dsimp only
      rw [← headerChompingAt_rest]
    | none =>
      dsimp only
      rw [← headerChompingAt_rest]
      dsimp only
      rw [← headerDigitAt_rest]

/-- The characters of the line at `p`, before its line break, satisfy `f`, which no line break does, exactly when
the first character from `p` on that does not satisfy `f` is a line break or there is none. -/
theorem line_all {f : Char → Bool} (hf : ∀ c, f c = true → breakChar c = false) (l : List Char) :
    (l.takeWhile (!breakChar ·)).all f = (l.dropWhile f).head?.all breakChar := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    by_cases hb : breakChar c = true
    · have hc : f c = false := by
        cases e : f c with
        | false => rfl
        | true => rw [hf c e] at hb; cases hb
      rw [List.takeWhile_cons_of_neg (by simp [hb]), List.dropWhile_cons_of_neg (by simp [hc])]
      simp [hb]
    · rw [List.takeWhile_cons_of_pos (by simpa using hb), List.all_cons]
      by_cases hc : f c = true
      · rw [hc, Bool.true_and, ih, List.dropWhile_cons_of_pos hc]
      · rw [List.dropWhile_cons_of_neg hc]
        simp only [Bool.not_eq_true] at hb hc
        simp [hb, hc]

/-- Whether the line at `p` has only spaces. -/
def blankAt (p : s.Pos) : Bool := allAt breakChar (spacesAt p)

theorem blankAt_eq (p : s.Pos) : blankAt p = (p.rest.takeWhile (!breakChar ·)).all (· == ' ') := by
  rw [blankAt, allAt_rest, spacesAt_rest, drop_indentOf,
    line_all (fun c h => by simp only [beq_iff_eq] at h; subst h; rfl)]

/-- Whether the characters of the line at `p` are all nb-chars. -/
def nbLineAt (p : s.Pos) : Bool := allAt breakChar (dropWhileAt nbChar p)

theorem nbLineAt_eq (p : s.Pos) : nbLineAt p = (p.rest.takeWhile (!breakChar ·)).all nbChar := by
  rw [nbLineAt, allAt_rest, dropWhileAt_rest, line_all (fun c h => by
    simp only [nbChar, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.2)]

/-- The end of the line at `p`, before its line break. -/
def lineEndPosAt (p : s.Pos) : s.Pos := dropWhileAt (!breakChar ·) p

theorem le_lineEndPosAt (p : s.Pos) : p ≤ lineEndPosAt p := le_dropWhileAt _ p

theorem lineBreakAt?_some {p r : s.Pos} (h : lineBreakAt? p = some r) : lineBreak? p.rest = some r.rest := by
  rw [← lineBreakAt?_rest, h]
  rfl

theorem lineBreakAt?_none {p : s.Pos} (h : lineBreakAt? p = none) : lineBreak? p.rest = none := by
  rw [← lineBreakAt?_rest, h]
  rfl

theorem lt_of_lineBreakAt? {p r : s.Pos} (h : lineBreakAt? p = some r) : p < r := by
  rw [lt_iff_length]
  exact lineBreak?_length (lineBreakAt?_some h)

/-- The line at `p` as `line` gives it. -/
theorem line_at {p r : s.Pos} (h : lineBreakAt? (lineEndPosAt p) = some r) :
    line p.rest = (p.rest.takeWhile (!breakChar ·), some r.rest) := by
  rw [line, ← lineBreakAt?_some h, lineEndPosAt, dropWhileAt_rest]

theorem line_at_none {p : s.Pos} (h : lineBreakAt? (lineEndPosAt p) = none) :
    line p.rest = (p.rest.takeWhile (!breakChar ·), none) := by
  rw [line, ← lineBreakAt?_none h, lineEndPosAt, dropWhileAt_rest]

theorem indentOf_line (l : List Char) : indentOf (l.takeWhile (!breakChar ·)) = indentOf l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    unfold indentOf at ih ⊢
    by_cases hc : c = ' '
    · subst hc
      simp only [List.takeWhile_cons, show (!breakChar ' ') = true from rfl, show (' ' == ' ') = true from rfl,
        ↓reduceIte, List.length_cons, ih]
    · by_cases hb : breakChar c = true
      · simp [hb, hc]
      · simp [hb, hc]

/-- The length of a line of only spaces. -/
theorem blank_length {l : List Char} (h : (l.takeWhile (!breakChar ·)).all (· == ' ') = true) :
    (l.takeWhile (!breakChar ·)).length = indentOf l := by
  rw [← indentOf_line]
  unfold indentOf
  generalize l.takeWhile (!breakChar ·) = m at h
  induction m with
  | nil => rfl
  | cons c t ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.length_cons, List.takeWhile_cons, beq_self_eq_true, ↓reduceIte]
    exact congrArg (· + 1) (ih h)

theorem detect_some {n : Int} {l₀ l r : List Char} {most : Nat} (h : line l₀ = (l, some r)) :
    detect n l₀ most = if l.all (· == ' ') then detect n r (max most l.length)
      else if n < indentOf l then (if most ≤ indentOf l then some (indentOf l) else none)
      else some (max (n + 1).toNat most) := by
  rw [detect]
  split
  · rename_i l' r' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i l' h'
    rw [h] at h'
    cases h'

theorem detect_none {n : Int} {l₀ l : List Char} {most : Nat} (h : line l₀ = (l, none)) :
    detect n l₀ most = if !l.all (· == ' ') && n < indentOf l then
        (if most ≤ indentOf l then some (indentOf l) else none)
      else some (max (n + 1).toNat most) := by
  rw [detect]
  split
  · rename_i l' r' h'
    rw [h] at h'
    cases h'
  · rename_i l' h'
    rw [h] at h'
    cases h'
    rfl

/-- `detect n` at `p`. -/
def detectAt (n : Int) (p : s.Pos) (most : Nat) : Option Nat :=
  match _h : lineBreakAt? (lineEndPosAt p) with
  | some r =>
    if blankAt p then detectAt n r (max most (indentAt p))
    else if n < indentAt p then (if most ≤ indentAt p then some (indentAt p) else none)
    else some (max (n + 1).toNat most)
  | none =>
    if !blankAt p && n < indentAt p then (if most ≤ indentAt p then some (indentAt p) else none)
    else some (max (n + 1).toNat most)
termination_by p
decreasing_by exact Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? _h)

theorem detectAt_eq (n : Int) (p : s.Pos) (most : Nat) : detectAt n p most = detect n p.rest most := by
  rw [detectAt]
  split
  · rename_i r h
    rw [detect_some (line_at h), ← blankAt_eq, indentOf_line, ← indentAt_eq]
    by_cases hb : blankAt p = true
    · rw [ite_eq_left hb, ite_eq_left hb, blank_length (by rw [← blankAt_eq]; exact hb), ← indentAt_eq]
      have hlt : p < r := Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? h)
      exact detectAt_eq n r _
    · rw [ite_eq_right hb, ite_eq_right hb]
  · rename_i h
    rw [detect_none (line_at_none h), ← blankAt_eq, indentOf_line, ← indentAt_eq]
termination_by p
decreasing_by assumption

/-- `acc` after `k` line feeds. -/
def newlines (acc : String) : Nat → String
  | 0 => acc
  | k + 1 => newlines (acc.push '\n') k

theorem newlines_toList (acc : String) (k : Nat) :
    (newlines acc k).toList = acc.toList ++ List.replicate k '\n' := by
  induction k generalizing acc with
  | zero => simp [newlines]
  | succ k ih => rw [newlines, ih, String.toList_push, List.replicate_succ, List.append_assoc]; rfl

/-- `acc` does not end with a line feed. -/
def Stripped (acc : String) : Prop := acc.toList.getLast? ≠ some '\n'

theorem strip_stripped {acc : String} (h : Stripped acc) (k : Nat) :
    ((acc.toList ++ List.replicate k '\n').reverse.dropWhile (· == '\n')).reverse = acc.toList := by
  rw [List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
  cases e : acc.toList.reverse with
  | nil =>
    rw [List.reverse_eq_nil_iff] at e
    rw [e]
    rfl
  | cons c t =>
    have hc : c ≠ '\n' := fun hc => h (by rw [← List.head?_reverse, e, hc]; rfl)
    rw [List.dropWhile_cons_of_neg (by simpa using hc), ← e, List.reverse_reverse]

/-- `chomp c` of the text `acc` and the `nl` line feeds after it, `text` when it has a line of text. -/
def chompS (c : Chomping) (acc : String) (nl : Nat) (text : Bool) : String :=
  match c with
  | .strip => acc
  | .clip => if text then acc.push '\n' else acc
  | .keep => newlines acc nl

theorem chompS_toList {acc : String} (h : Stripped acc) (c : Chomping) (nl : Nat) (text : Bool) :
    (chompS c acc nl text).toList = chomp c (acc.toList ++ List.replicate nl '\n') text := by
  cases c with
  | strip => rw [chompS, chomp, strip_stripped h]
  | clip =>
    rw [chompS, chomp, strip_stripped h]
    cases text <;> simp [String.toList_push]
  | keep => rw [chompS, chomp, newlines_toList]

/-- Whether the line at `p` holds a line of text at indentation `ind` of a literal scalar. -/
def textLineAt (ind : Nat) (p : s.Pos) : Bool :=
  decide (ind ≤ indentAt p) && anyAt (!breakChar ·) (dropAt p ind) && nbLineAt p

theorem line_long (l : List Char) (k : Nat) (hk : k ≤ indentOf l) :
    k < (l.takeWhile (!breakChar ·)).length ↔ (l.drop k).head?.any (!breakChar ·) = true := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons c t =>
      by_cases hb : breakChar c = true
      · simp [hb]
      · simp [hb]
  | succ k ih =>
    cases l with
    | nil => simp [indentOf] at hk
    | cons c t =>
      have hc : c = ' ' := by
        cases e : (c == ' ') with
        | true => simpa using e
        | false => simp [indentOf, e] at hk
      subst hc
      have hk' : k ≤ indentOf t := by
        simp only [indentOf, List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hk
        exact Nat.le_of_succ_le_succ hk
      simp only [List.takeWhile_cons, show (!breakChar ' ') = true from rfl, ↓reduceIte, List.length_cons,
        List.drop_succ_cons]
      rw [← ih t hk']
      omega

theorem take_blank (l : List Char) (k : Nat) :
    (l.take k).all (· == ' ') = true ↔ min k l.length ≤ indentOf l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons c t =>
      by_cases hc : c = ' '
      · subst hc
        simp only [List.take_succ_cons, List.all_cons, beq_self_eq_true, Bool.true_and, ih, indentOf,
          List.takeWhile_cons, ↓reduceIte, List.length_cons]
        omega
      · have : (c == ' ') = false := by simpa using hc
        simp only [List.take_succ_cons, List.all_cons, this, Bool.false_and, Bool.false_eq_true, false_iff,
          indentOf, List.takeWhile_cons, ↓reduceIte, List.length_nil, List.length_cons]
        omega

theorem textLineAt_iff (ind : Nat) (p : s.Pos) :
    textLineAt ind p = true ↔ (ind < (p.rest.takeWhile (!breakChar ·)).length ∧
      (((p.rest.takeWhile (!breakChar ·)).take ind).all (· == ' ') = true ∧
        (p.rest.takeWhile (!breakChar ·)).all nbChar = true)) := by
  unfold textLineAt
  rw [anyAt_rest, dropAt_rest, ← nbLineAt_eq, indentAt_eq, take_blank, indentOf_line]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, ha⟩, hn⟩
    have h1 := (line_long p.rest ind hi).mpr ha
    exact ⟨h1, by rw [Nat.min_eq_left (Nat.le_of_lt h1)]; exact hi, hn⟩
  · rintro ⟨h1, h2, hn⟩
    rw [Nat.min_eq_left (Nat.le_of_lt h1)] at h2
    exact ⟨⟨h2, (line_long p.rest ind h2).mp h1⟩, hn⟩

theorem blankAt_iff (ind : Nat) (p : s.Pos) :
    (blankAt p && decide (indentAt p ≤ ind)) = true ↔ ((p.rest.takeWhile (!breakChar ·)).length ≤ ind ∧
      (p.rest.takeWhile (!breakChar ·)).all (· == ' ') = true) := by
  rw [blankAt_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hi⟩
    rw [blank_length hb, ← indentAt_eq]
    exact ⟨hi, hb⟩
  · rintro ⟨hi, hb⟩
    rw [blank_length hb, ← indentAt_eq] at hi
    exact ⟨hb, hi⟩

/-- `literalLines ind` at `p`, after the text `acc` and `nl` line feeds, `text` when a line of text came before:
the text, the line feeds after it, whether a line of text came, and where the lines stop. -/
def literalLinesAt (ind : Nat) (p : s.Pos) (acc : String) (nl : Nat) (text : Bool) :
    Option (String × Nat × Bool × s.Pos) :=
  match _h : lineBreakAt? (lineEndPosAt p) with
  | some r =>
    if blankAt p && decide (indentAt p ≤ ind) then literalLinesAt ind r acc (nl + 1) text
    else if textLineAt ind p then
      literalLinesAt ind r (newlines acc nl ++ textBetween (dropAt p ind) (lineEndPosAt p)) 1 true
    else some (acc, nl, text, p)
  | none =>
    if anyAt (!breakChar ·) p && ((blankAt p && decide (indentAt p ≤ ind)) || textLineAt ind p) then none
    else some (acc, nl, text, p)
termination_by p
decreasing_by
  all_goals exact Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? _h)

theorem textBetween_line {ind : Nat} {p : s.Pos} (h : ind < (p.rest.takeWhile (!breakChar ·)).length) :
    (textBetween (dropAt p ind) (lineEndPosAt p)).toList = (p.rest.takeWhile (!breakChar ·)).drop ind := by
  have hle : dropAt p ind ≤ lineEndPosAt p := by
    rw [le_iff_length, dropAt_rest, lineEndPosAt, dropWhileAt_rest, List.length_drop]
    have := congrArg List.length (List.takeWhile_append_dropWhile (p := (!breakChar ·)) (l := p.rest))
    rw [List.length_append] at this
    omega
  have e := rest_textBetween hle
  rw [dropAt_rest, lineEndPosAt, dropWhileAt_rest] at e
  conv at e => lhs; rw [← List.takeWhile_append_dropWhile (p := (!breakChar ·)) (l := p.rest)]
  rw [List.drop_append_of_le_length (Nat.le_of_lt h)] at e
  exact (List.append_cancel_right e).symm

theorem literalLinesAt_rest (ind : Nat) (p : s.Pos) (acc : String) (nl : Nat) (text : Bool) :
    (literalLinesAt ind p acc nl text).map
        (fun x => (x.1.toList ++ List.replicate x.2.1 '\n', x.2.2.1, x.2.2.2.rest)) =
      (literalLines ind p.rest).map (fun x => (acc.toList ++ List.replicate nl '\n' ++ x.1, text || x.2.1, x.2.2)) := by
  rw [literalLinesAt]
  split
  · rename_i r h
    rw [literalLines_some (line_at h)]
    have hlt : p < r := Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? h)
    by_cases h1 : (p.rest.takeWhile (!breakChar ·)).length ≤ ind ∧
        (p.rest.takeWhile (!breakChar ·)).all (· == ' ') = true
    · rw [ite_eq_left ((blankAt_iff ind p).mpr h1), ite_eq_left h1, literalLinesAt_rest ind r acc (nl + 1) text,
        Option.map_map]
      congr 1
      funext x
      simp [List.replicate_succ', List.append_assoc]
    · rw [ite_eq_right (fun e => h1 ((blankAt_iff ind p).mp e)), ite_eq_right h1]
      by_cases h2 : ind < (p.rest.takeWhile (!breakChar ·)).length ∧
          (((p.rest.takeWhile (!breakChar ·)).take ind).all (· == ' ') = true ∧
            (p.rest.takeWhile (!breakChar ·)).all nbChar = true)
      · rw [ite_eq_left ((textLineAt_iff ind p).mpr h2), ite_eq_left h2, literalLinesAt_rest, Option.map_map]
        congr 1
        funext x
        simp [String.toList_append, newlines_toList, textBetween_line h2.1, List.append_assoc]
      · rw [ite_eq_right (fun e => h2 ((textLineAt_iff ind p).mp e)), ite_eq_right h2]
        simp
  · rename_i h
    rw [literalLines_none (line_at_none h)]
    have hne : (anyAt (!breakChar ·) p = true) ↔ p.rest.takeWhile (!breakChar ·) ≠ [] := by
      rw [anyAt_rest]
      cases p.rest with
      | nil => simp
      | cons c t =>
        by_cases hb : breakChar c = true
        · simp [hb]
        · simp [hb]
    have hiff : (anyAt (!breakChar ·) p && ((blankAt p && decide (indentAt p ≤ ind)) || textLineAt ind p)) = true ↔
        (p.rest.takeWhile (!breakChar ·) ≠ [] ∧
          (((p.rest.takeWhile (!breakChar ·)).length ≤ ind ∧ (p.rest.takeWhile (!breakChar ·)).all (· == ' ') = true) ∨
            (ind < (p.rest.takeWhile (!breakChar ·)).length ∧
              ((p.rest.takeWhile (!breakChar ·)).take ind).all (· == ' ') = true ∧
                (p.rest.takeWhile (!breakChar ·)).all nbChar = true))) := by
      rw [Bool.and_eq_true, Bool.or_eq_true, hne, blankAt_iff, textLineAt_iff]
    by_cases h3 : p.rest.takeWhile (!breakChar ·) ≠ [] ∧
        (((p.rest.takeWhile (!breakChar ·)).length ≤ ind ∧ (p.rest.takeWhile (!breakChar ·)).all (· == ' ') = true) ∨
          (ind < (p.rest.takeWhile (!breakChar ·)).length ∧
            ((p.rest.takeWhile (!breakChar ·)).take ind).all (· == ' ') = true ∧
              (p.rest.takeWhile (!breakChar ·)).all nbChar = true))
    · rw [ite_eq_left h3, ite_eq_left (hiff.mpr h3)]
      rfl
    · rw [ite_eq_right h3, ite_eq_right (fun e => h3 (hiff.mp e))]
      simp
termination_by p
decreasing_by all_goals assumption

theorem literalLinesAt_stripped (ind : Nat) (p : s.Pos) {acc : String} {nl : Nat} {text : Bool}
    {acc' : String} {nl' : Nat} {text' : Bool} {r : s.Pos} :
    literalLinesAt ind p acc nl text = some (acc', nl', text', r) → Stripped acc → Stripped acc' := by
  intro h hc
  rw [literalLinesAt] at h
  split at h
  · rename_i r' h'
    have hlt : p < r' := Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? h')
    split at h
    · exact literalLinesAt_stripped ind r' h hc
    · split at h
      · rename_i _ h2
        refine literalLinesAt_stripped ind r' h ?_
        rw [textLineAt_iff] at h2
        intro e
        rw [String.toList_append, List.getLast?_append, textBetween_line h2.1] at e
        cases e' : ((p.rest.takeWhile (!breakChar ·)).drop ind).getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff, List.drop_eq_nil_iff] at e'
          omega
        | some c =>
          rw [e'] at e
          simp only [Option.some_or, Option.some.injEq] at e
          subst e
          have hm := List.mem_of_mem_drop (List.mem_of_getLast? e')
          have := List.all_eq_true.mp h2.2.2 _ hm
          simp [nbChar, breakChar] at this
      · cases h
        exact hc
  · split at h
    · cases h
    · cases h
      exact hc
termination_by p
decreasing_by all_goals assumption

/-- `trail ind` at `p`. -/
def trailAt (ind : Nat) (p : s.Pos) : s.Pos :=
  if indentAt p < ind ∧ (next? (spacesAt p)).map (·.1) = some '#' then
    match restOfLineAt? true p with
    | some r => commentLinesAt r
    | none => p
  else p

theorem trailAt_rest (ind : Nat) (p : s.Pos) : (trailAt ind p).rest = trail ind p.rest := by
  unfold trailAt trail
  rw [indentAt_eq, ← head?_rest, spacesAt_rest]
  split
  · split
    · rename_i r h
      rw [restOfLineAt?_some h, commentLinesAt_rest]
    · rename_i h
      rw [restOfLineAt?_none h]
  · rfl

/-- The content indentation of a literal scalar of a node at indentation `n` with indentation indicator `m`, if any,
from the line at `u`. -/
def indentFor (n : Int) (m : Option Nat) (u : s.Pos) : Option Nat :=
  match m with
  | some m => if 0 ≤ n then some (n.toNat + m) else none
  | none => detectAt n u 0

theorem literal?_eq (n : Int) (l : List Char) : literal? n l =
    (restOfLine? false (header l).2.2).bind fun u =>
      ((match (header l).1 with
        | some m => if 0 ≤ n then some (n.toNat + m) else none
        | none => detect n u 0).bind fun ind =>
        (literalLines ind u).bind fun lines =>
          some (String.ofList (chomp (header l).2.1 lines.1 lines.2.1), trail ind lines.2.2)) := by
  unfold literal?
  cases restOfLine? false (header l).2.2 with
  | none => rfl
  | some u =>
    cases (header l).1 with
    | some m =>
      by_cases h : 0 ≤ n
      · simp [h]
      · simp [h]
    | none => rfl

/-- `literal? n` at `p`, after the `|`. -/
def literalAt? (n : Int) (p : s.Pos) : Option (String × s.Pos) :=
  match restOfLineAt? false (headerAt p).2.2 with
  | some u =>
    match indentFor n (headerAt p).1 u with
    | some ind =>
      match literalLinesAt ind u "" 0 false with
      | some (acc, nl, text, r) => some (chompS (headerAt p).2.1 acc nl text, trailAt ind r)
      | none => none
    | none => none
  | none => none

theorem literalAt?_rest (n : Int) (p : s.Pos) :
    (literalAt? n p).map (fun x => (x.1, x.2.rest)) = literal? n p.rest := by
  rw [literal?_eq, ← headerAt_rest]
  unfold literalAt?
  dsimp only
  cases hu : restOfLineAt? false (headerAt p).2.2 with
  | none => rw [restOfLineAt?_none hu]; rfl
  | some u =>
    rw [restOfLineAt?_some hu]
    dsimp only
    rw [Option.bind_some]
    have hi : (match (headerAt p).1 with
        | some m => if 0 ≤ n then some (n.toNat + m) else none
        | none => detect n u.rest 0) = indentFor n (headerAt p).1 u := by
      unfold indentFor
      cases (headerAt p).1 with
      | some m => rfl
      | none => rw [detectAt_eq]
    rw [hi]
    cases indentFor n (headerAt p).1 u with
    | none => rfl
    | some ind =>
      dsimp only
      rw [Option.bind_some]
      have e := literalLinesAt_rest ind u "" 0 false
      simp only [String.toList_empty, List.replicate_zero, List.append_nil, List.nil_append, Bool.false_or] at e
      have e' : literalLines ind u.rest = (literalLinesAt ind u "" 0 false).map
          (fun x => (x.1.toList ++ List.replicate x.2.1 '\n', x.2.2.1, x.2.2.2.rest)) := by
        rw [e]
        cases literalLines ind u.rest <;> rfl
      rw [e']
      cases hl : literalLinesAt ind u "" 0 false with
      | none => rfl
      | some x =>
        obtain ⟨acc, nl, text, r⟩ := x
        have hc := literalLinesAt_stripped ind u hl (by simp [Stripped])
        simp only [Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq]
        refine ⟨?_, trailAt_rest ind r⟩
        rw [← chompS_toList hc, String.ofList_toList]

/-! ### Documents -/

theorem lineBreak?_eq {l r : List Char} (h : lineBreak? l = some r) : ∃ b, l = b ++ r := by
  unfold lineBreak? at h
  split at h <;> cases h
  · exact ⟨['\r', '\n'], rfl⟩
  · exact ⟨['\r'], rfl⟩
  · exact ⟨['\n'], rfl⟩

theorem line_eq {l x r : List Char} (h : line l = (x, some r)) : ∃ b, l = b ++ r := by
  simp only [line, Prod.mk.injEq] at h
  obtain ⟨b, e⟩ := lineBreak?_eq h.2
  exact ⟨l.takeWhile (!breakChar ·) ++ b, by
    rw [List.append_assoc, ← e, List.takeWhile_append_dropWhile]⟩

theorem take_suffix {l r b : List Char} (e : l = b ++ r) : l.take (l.length - r.length) = b := by
  subst e
  rw [List.length_append, Nat.add_sub_cancel, List.take_left' rfl]

theorem splitDocument_append (l : List Char) : (splitDocument l).1 ++ (splitDocument l).2 = l := by
  cases h : line l with
  | mk x o =>
    cases o with
    | none => rw [splitDocument_none h, List.append_nil]
    | some r =>
      have hlt := line_length h
      obtain ⟨b, e⟩ := line_eq h
      rw [splitDocument_some h, take_suffix e]
      split
      · exact e.symm
      · rw [List.append_assoc, splitDocument_append r]
        exact e.symm
termination_by l.length

/-- Where `splitDocument` at `p` splits the text: where the rest starts. -/
def splitAt (p : s.Pos) : s.Pos :=
  match _h : lineBreakAt? (lineEndPosAt p) with
  | some r => if markerAt r then r else splitAt r
  | none => s.endPos
termination_by p
decreasing_by exact Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? _h)

theorem splitAt_rest (p : s.Pos) : (splitAt p).rest = (splitDocument p.rest).2 := by
  rw [splitAt]
  split
  · rename_i r h
    rw [splitDocument_some (line_at h), markerAt_eq]
    split
    · rfl
    · have hlt : p < r := Std.lt_of_le_of_lt (le_lineEndPosAt p) (lt_of_lineBreakAt? h)
      exact splitAt_rest r
  · rename_i h
    rw [splitDocument_none (line_at_none h), rest_endPos]
termination_by p
decreasing_by assumption

theorem le_splitAt (p : s.Pos) : p ≤ splitAt p := by
  rw [le_iff_length, splitAt_rest]
  have := congrArg List.length (splitDocument_append p.rest)
  rw [List.length_append] at this
  omega

theorem splitAt_document (p : s.Pos) :
    (s.slice p (splitAt p) (le_splitAt p)).copy.toList = (splitDocument p.rest).1 := by
  have h := rest_append (le_splitAt p)
  rw [splitAt_rest] at h
  conv at h => lhs; rw [← splitDocument_append p.rest]
  exact (List.append_cancel_right h).symm

/-! ### Where the lexical functions stop -/

theorem separateAt?_some {n : Int} {p x : s.Pos} (h : separateAt? n p = some x) : separate? n p.rest = some x.rest := by
  rw [← separateAt?_rest, h]
  rfl

theorem separateAt?_none {n : Int} {p : s.Pos} (h : separateAt? n p = none) : separate? n p.rest = none := by
  rw [← separateAt?_rest, h]
  rfl

theorem le_of_separateAt? {n : Int} {p x : s.Pos} (h : separateAt? n p = some x) : p ≤ x := by
  rw [le_iff_length]
  exact separate?_length (separateAt?_some h)

theorem linePrefixAt?_some {n : Int} {p q : s.Pos} (h : linePrefixAt? n p = some q) :
    linePrefix? n p.rest = some q.rest := by
  rw [← linePrefixAt?_rest, h]
  rfl

theorem linePrefixAt?_none {n : Int} {p : s.Pos} (h : linePrefixAt? n p = none) : linePrefix? n p.rest = none := by
  rw [← linePrefixAt?_rest, h]
  rfl

theorem le_of_linePrefixAt? {n : Int} {p q : s.Pos} (h : linePrefixAt? n p = some q) : p ≤ q := by
  rw [le_iff_length]
  exact linePrefix?_length (linePrefixAt?_some h)

theorem lineAtAt_some {k : Nat} {p u : s.Pos} (h : lineAtAt k p = some u) : lineAt k p.rest = some u.rest := by
  rw [← lineAtAt_rest, h]
  rfl

theorem lineAtAt_none {k : Nat} {p : s.Pos} (h : lineAtAt k p = none) : lineAt k p.rest = none := by
  rw [← lineAtAt_rest, h]
  rfl

theorem le_of_lineAtAt? {k : Nat} {p u : s.Pos} (h : lineAtAt k p = some u) : p ≤ u := by
  rw [le_iff_length]
  exact lineAt_length (lineAtAt_some h)

theorem literalAt?_some {n : Int} {p r : s.Pos} {t : String} (h : literalAt? n p = some (t, r)) :
    literal? n p.rest = some (t, r.rest) := by
  rw [← literalAt?_rest, h]
  rfl

theorem literalAt?_none {n : Int} {p : s.Pos} (h : literalAt? n p = none) : literal? n p.rest = none := by
  rw [← literalAt?_rest, h]
  rfl

theorem le_of_literalAt? {n : Int} {p r : s.Pos} {t : String} (h : literalAt? n p = some (t, r)) : p ≤ r := by
  rw [le_iff_length]
  exact literal?_length (literalAt?_some h)

theorem lt_dropWhileAt_white {p : s.Pos} (h : anyAt white p = true) : p < dropWhileAt white p := by
  rw [lt_iff_length, dropWhileAt_rest]
  exact dropWhile_white_length (by rw [← anyAt_rest]; exact h)

theorem lt_spacesAt {p : s.Pos} (h : 1 ≤ indentAt p) : p < spacesAt p := by
  rw [lt_iff_length, spacesAt_rest]
  rw [indentAt_eq] at h
  exact drop_indentOf_length h

end ExactJSON.YAML

end
