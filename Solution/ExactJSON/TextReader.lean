module

public import ExactJSON.Canonical
public import ExactJSON.ReadSpec
public import Solution.ExactJSON.DigitAcc
public import Solution.ExactJSON.Utf8
public import ExactJSON.ValueLaws

/-!
What the readers of other formats, those of `yaml/` and `toml/`, share. Each reads a UTF-8 text by a function for
each relation, within a bound on the depth of the value, at a position of the text, and refuses a text at the byte
offset of the position where it stops. A position's `rest`, the characters of the text from it on, is what a reader
of lists of characters would read there: the functions here each compute at a position what a function on lists
computes on its rest, so that a reader is shown to compute what a model on lists, the one its proofs are about,
computes. What a function of a model leaves of its input is a `Rest`. `readUtf8` reads the bytes as a text, and reads
exactly what the format's relations hold when the reader of the text does (`readUtf8_iff`). A number's digits are read
into a `DigitAcc` (`pushWhileAt`), not a list. The readers bound a value's depth by its items' or its members', and
tell members apart by their keys, by the lemmas of `ExactJSON.ValueLaws`, which this module imports.
-/

@[expose] public section

namespace ExactJSON

/-! ### Reading characters -/

/-- What a function leaves of its input `s₀`: a list no longer than `s₀`. -/
abbrev Rest (s₀ : List Char) : Type := {r : List Char // r.length ≤ s₀.length}

theorem lex_left {a b i j : Nat} (h : a < b) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := Prod.Lex.left _ _ h

theorem lex_right {a b i j : Nat} (h : a ≤ b) (hij : i < j) : Prod.Lex (· < ·) (· < ·) (a, i) (b, j) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ hij

theorem dropWhile_length_le (p : Char → Bool) (s : List Char) : (s.dropWhile p).length ≤ s.length :=
  (List.dropWhile_suffix p).length_le

theorem dropWhile_eq_nil_iff {α : Type} {f : α → Bool} {l : List α} : l.dropWhile f = [] ↔ l.all f = true := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases hx : f x = true <;> simp [hx, ih]

theorem takeWhile_of_all {α : Type} {f : α → Bool} {l : List α} (h : l.all f = true) : l.takeWhile f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.takeWhile_cons_of_pos h.1, ih h.2]

/-! ### Positions -/

section Positions

open String

/-- The characters of the text from `p` on: what a reader of lists of characters would read there. -/
def _root_.String.Slice.Pos.rest {s : Slice} (p : s.Pos) : List Char := (s.sliceFrom p).copy.toList

/-- What a function leaves of the text from `p₀` on: a position no earlier than `p₀`. -/
abbrev After {s : Slice} (p₀ : s.Pos) : Type := {q : s.Pos // p₀ ≤ q}

theorem rest_next {s : Slice} (p : s.Pos) (h : p ≠ s.endPos) : p.rest = p.get h :: (p.next h).rest := by
  have e := p.splits.eq_right (Slice.Pos.splits_next_right p h)
  simp only [Slice.Pos.rest, e, String.toList_append, String.toList_singleton, List.cons_append, List.nil_append]

theorem rest_endPos {s : Slice} : s.endPos.rest = [] := by
  simp [Slice.Pos.rest]

theorem rest_eq_nil {s : Slice} {p : s.Pos} : p.rest = [] ↔ p = s.endPos := by
  rw [p.splits.eq_endPos_iff, Slice.Pos.rest, String.toList_eq_nil_iff]

theorem rest_inj {s : Slice} {p q : s.Pos} : p.rest = q.rest ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' : (s.sliceFrom p).copy = (s.sliceFrom q).copy := String.toList_injective h
  exact p.splits.pos_eq_of_eq_right (h' ▸ q.splits)

/-- The character at `p` and the position after it, unless `p` is the end of the text. -/
@[inline] def next? {s : Slice} (p : s.Pos) : Option (Char × s.Pos) :=
  if h : p = s.endPos then none else some (p.get h, p.next h)

theorem next?_some {s : Slice} {p q : s.Pos} {c : Char} : next? p = some (c, q) ↔ p.rest = c :: q.rest := by
  unfold next?
  split
  · rename_i h
    subst h
    simp [rest_endPos]
  · rename_i h
    rw [rest_next p h]
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, rest_inj]

theorem next?_none {s : Slice} {p : s.Pos} : next? p = none ↔ p.rest = [] := by
  unfold next?
  split
  · rename_i h
    simp [h, rest_endPos]
  · rename_i h
    simp [rest_next p h]

theorem next?_of_rest {s : Slice} {p : s.Pos} {c : Char} {t : List Char} (h : p.rest = c :: t) :
    ∃ q, next? p = some (c, q) ∧ q.rest = t := by
  have hp : p ≠ s.endPos := fun e => by rw [← rest_eq_nil] at e; simp [e] at h
  have := rest_next p hp
  rw [h] at this
  obtain ⟨rfl, rfl⟩ := List.cons.inj this
  exact ⟨p.next hp, by simp [next?, hp], rfl⟩

/-- The position after the characters `cs` at `p`, if they are there. -/
def matchAt? {s : Slice} (p : s.Pos) : List Char → Option s.Pos
  | [] => some p
  | c :: cs =>
    match next? p with
    | some (c', q) => if c' = c then matchAt? q cs else none
    | none => none

theorem matchAt?_some {s : Slice} {p q : s.Pos} {cs : List Char} :
    matchAt? p cs = some q ↔ p.rest = cs ++ q.rest := by
  induction cs generalizing p with
  | nil => simp [matchAt?, rest_inj, eq_comm]
  | cons c cs ih =>
    unfold matchAt?
    cases h : next? p with
    | none => simp [next?_none.mp h]
    | some x =>
      obtain ⟨c', q'⟩ := x
      rw [next?_some.mp h]
      by_cases hc : c' = c
      · subst hc; simp [ih]
      · simp [hc]

theorem matchAt?_of_rest {s : Slice} {p : s.Pos} {cs r : List Char} (h : p.rest = cs ++ r) :
    ∃ q, matchAt? p cs = some q ∧ q.rest = r := by
  induction cs generalizing p with
  | nil => exact ⟨p, rfl, h⟩
  | cons c cs ih =>
    obtain ⟨q, hq, hr⟩ := next?_of_rest h
    obtain ⟨q', hq', hr'⟩ := ih hr
    exact ⟨q', by simp [matchAt?, hq, hq'], hr'⟩

theorem matchAt?_none {s : Slice} {p : s.Pos} {cs : List Char} :
    matchAt? p cs = none ↔ ∀ r, p.rest ≠ cs ++ r := by
  constructor
  · intro h r e
    obtain ⟨q, hq, -⟩ := matchAt?_of_rest e
    rw [h] at hq
    cases hq
  · intro h
    cases hm : matchAt? p cs with
    | none => rfl
    | some q => exact absurd (matchAt?_some.mp hm) (h q.rest)

/-- The `k` characters at `p` and the position after them, if there are `k`. -/
def takeAt {s : Slice} (p : s.Pos) : Nat → Option (List Char × s.Pos)
  | 0 => some ([], p)
  | k + 1 =>
    match next? p with
    | some (c, q) => (takeAt q k).map fun x => (c :: x.1, x.2)
    | none => none

theorem takeAt_some {s : Slice} {p q : s.Pos} {k : Nat} {l : List Char} :
    takeAt p k = some (l, q) ↔ l.length = k ∧ p.rest = l ++ q.rest := by
  induction k generalizing p l with
  | zero =>
    simp only [takeAt, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨rfl, h⟩; simp [rest_inj] at h; exact ⟨rfl, h⟩
  | succ k ih =>
    unfold takeAt
    cases h : next? p with
    | none =>
      simp only [next?_none.mp h, reduceCtorEq, false_iff, not_and]
      intro hl he
      cases l with
      | nil => simp at hl
      | cons => simp at he
    | some x =>
      obtain ⟨c, q'⟩ := x
      rw [next?_some.mp h]
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨l', q'', hl, rfl, rfl⟩
        obtain ⟨h1, h2⟩ := ih.mp hl
        simp [h1, h2]
      · intro ⟨hlen, hr⟩
        cases l with
        | nil => simp at hlen
        | cons c' l =>
          simp only [List.cons_append, List.cons.injEq] at hr
          obtain ⟨rfl, hr⟩ := hr
          exact ⟨l, q, ih.mpr ⟨by simpa using hlen, hr⟩, rfl, rfl⟩

theorem takeAt_none {s : Slice} {p : s.Pos} {k : Nat} : takeAt p k = none ↔ p.rest.length < k := by
  induction k generalizing p with
  | zero => simp [takeAt]
  | succ k ih =>
    unfold takeAt
    cases h : next? p with
    | none => simp [next?_none.mp h]
    | some x =>
      obtain ⟨c, q⟩ := x
      rw [next?_some.mp h]
      simp [ih]

theorem rest_startPos {s : Slice} : s.startPos.rest = s.copy.toList := by
  have e := s.startPos.splits.eq_right (Slice.splits_startPos s)
  simp only [Slice.Pos.rest, e]

theorem rest_toSlice (t : String) : t.toSlice.startPos.rest = t.toList := by
  rw [rest_startPos, copy_toSlice]

theorem rest_append {s : Slice} {p q : s.Pos} (h : p ≤ q) : p.rest = (s.slice p q h).copy.toList ++ q.rest := by
  obtain ⟨t₁, t₂, h₁, h₂⟩ := Slice.copy_slice_eq_iff_splits.mp ⟨h, rfl⟩
  have e₁ := p.splits.eq_right h₁
  have e₂ := q.splits.eq_right h₂
  simp only [Slice.Pos.rest, e₁, e₂, String.toList_append]

theorem rest_length_le {s : Slice} {p q : s.Pos} (h : p ≤ q) : q.rest.length ≤ p.rest.length := by
  rw [rest_append h, List.length_append]
  omega

theorem rest_length_lt {s : Slice} {p q : s.Pos} (h : p < q) : q.rest.length < p.rest.length := by
  have hp := Slice.Pos.ne_endPos_of_lt h
  have := rest_length_le (Slice.Pos.next_le_of_lt (h := hp) h)
  rw [rest_next p hp, List.length_cons]
  omega

theorem le_iff_length {s : Slice} {p q : s.Pos} : p ≤ q ↔ q.rest.length ≤ p.rest.length := by
  refine ⟨rest_length_le, fun h => Slice.Pos.le_of_not_lt fun h' => ?_⟩
  have := rest_length_lt h'
  omega

theorem lt_iff_length {s : Slice} {p q : s.Pos} : p < q ↔ q.rest.length < p.rest.length := by
  refine ⟨rest_length_lt, fun h => ?_⟩
  by_cases h' : q ≤ p
  · have := rest_length_le h'
    omega
  · simp only [Slice.Pos.le_iff, Slice.Pos.lt_iff, String.Pos.Raw.le_iff, String.Pos.Raw.lt_iff] at h' ⊢
    omega

theorem lt_of_next? {s : Slice} {p q : s.Pos} {c : Char} (h : next? p = some (c, q)) : p < q := by
  rw [lt_iff_length, next?_some.mp h, List.length_cons]
  omega

theorem lt_of_matchAt? {s : Slice} {p q : s.Pos} {cs : List Char} (h : matchAt? p cs = some q) (hc : cs ≠ []) :
    p < q := by
  rw [lt_iff_length, matchAt?_some.mp h, List.length_append]
  cases cs with
  | nil => exact absurd rfl hc
  | cons => simp only [List.length_cons]; omega

theorem le_of_takeAt {s : Slice} {p q : s.Pos} {k : Nat} {l : List Char} (h : takeAt p k = some (l, q)) :
    p ≤ q := by
  obtain ⟨-, hr⟩ := takeAt_some.mp h
  rw [le_iff_length, hr, List.length_append]
  omega

theorem lt_of_takeAt {s : Slice} {p q : s.Pos} {k : Nat} {l : List Char} (h : takeAt p k = some (l, q)) (hk : 0 < k) :
    p < q := by
  obtain ⟨hl, hr⟩ := takeAt_some.mp h
  rw [lt_iff_length, hr, List.length_append]
  omega

/-- The position after the characters from `p` on that satisfy `f`. -/
@[specialize]
def dropWhileAt {s : Slice} (f : Char → Bool) (p : s.Pos) : s.Pos :=
  if h : p = s.endPos then p else if f (p.get h) then dropWhileAt f (p.next h) else p
termination_by p

theorem dropWhileAt_rest {s : Slice} (f : Char → Bool) (p : s.Pos) :
    (dropWhileAt f p).rest = p.rest.dropWhile f := by
  fun_induction dropWhileAt f p with
  | case1 => simp [rest_endPos]
  | case2 p h hf ih => rw [ih, rest_next p h, List.dropWhile_cons_of_pos hf]
  | case3 p h hf => rw [rest_next p h, List.dropWhile_cons_of_neg hf]

theorem le_dropWhileAt {s : Slice} (f : Char → Bool) (p : s.Pos) : p ≤ dropWhileAt f p := by
  rw [le_iff_length, dropWhileAt_rest]
  exact (List.dropWhile_suffix f).length_le

theorem head?_rest {s : Slice} (p : s.Pos) : p.rest.head? = (next? p).map (·.1) := by
  cases h : next? p with
  | none => rw [next?_none.mp h]; rfl
  | some x => obtain ⟨c, q⟩ := x; rw [next?_some.mp h]; rfl

/-- Whether the character at `p` satisfies `f`; false at the end of the text. -/
def anyAt {s : Slice} (f : Char → Bool) (p : s.Pos) : Bool :=
  match next? p with
  | some (c, _) => f c
  | none => false

theorem anyAt_rest {s : Slice} (f : Char → Bool) (p : s.Pos) : anyAt f p = p.rest.head?.any f := by
  rw [head?_rest]
  unfold anyAt
  split <;> simp_all

/-- Whether the character at `p` satisfies `f`; true at the end of the text. -/
def allAt {s : Slice} (f : Char → Bool) (p : s.Pos) : Bool :=
  match next? p with
  | some (c, _) => f c
  | none => true

theorem allAt_rest {s : Slice} (f : Char → Bool) (p : s.Pos) : allAt f p = p.rest.head?.all f := by
  rw [head?_rest]
  unfold allAt
  split <;> simp_all

/-- The position `k` characters after `p`, or the end of the text if it comes first. -/
def dropAt {s : Slice} (p : s.Pos) : Nat → s.Pos
  | 0 => p
  | k + 1 =>
    match next? p with
    | some (_, q) => dropAt q k
    | none => p

theorem dropAt_rest {s : Slice} (p : s.Pos) (k : Nat) : (dropAt p k).rest = p.rest.drop k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold dropAt
    split
    · rename_i c q h
      rw [ih, next?_some.mp h, List.drop_succ_cons]
    · rename_i h
      rw [next?_none.mp h, List.drop_nil]

theorem le_dropAt {s : Slice} (p : s.Pos) (k : Nat) : p ≤ dropAt p k := by
  rw [le_iff_length, dropAt_rest, List.length_drop]
  omega

/-- The number of characters from `p` on that satisfy `f`, after `n` of them. -/
def countAt {s : Slice} (f : Char → Bool) (p : s.Pos) (n : Nat) : Nat :=
  if h : p = s.endPos then n else if f (p.get h) then countAt f (p.next h) (n + 1) else n
termination_by p

theorem countAt_eq {s : Slice} (f : Char → Bool) (p : s.Pos) (n : Nat) :
    countAt f p n = n + (p.rest.takeWhile f).length := by
  fun_induction countAt f p n with
  | case1 n => simp [rest_endPos]
  | case2 p n h hf ih => rw [ih, rest_next p h, List.takeWhile_cons_of_pos hf, List.length_cons]; omega
  | case3 p n h hf => rw [rest_next p h, List.takeWhile_cons_of_neg hf]; rfl

/-- The text from `p` to the position after the characters there that satisfy `f` holds those characters. -/
theorem takeWhile_slice {s : Slice} (f : Char → Bool) (p : s.Pos) :
    (s.slice p (dropWhileAt f p) (le_dropWhileAt f p)).copy.toList = p.rest.takeWhile f := by
  have h := rest_append (le_dropWhileAt f p)
  rw [dropWhileAt_rest] at h
  have h2 := (List.takeWhile_append_dropWhile (p := f) (l := p.rest)).trans h
  exact (List.append_cancel_right h2).symm

/-- The characters from `p` on that satisfy `f`, as digits in base `b` of the values that `val` gives them, after
those of `a`; and the position after them. -/
@[specialize]
def pushWhileAt {s : Slice} (f : Char → Bool) (val : Char → Nat) (b : Nat) (p : s.Pos) (a : DigitAcc) :
    DigitAcc × s.Pos :=
  if h : p = s.endPos then (a, p)
  else if f (p.get h) then pushWhileAt f val b (p.next h) (a.push b (val (p.get h))) else (a, p)
termination_by p

theorem pushWhileAt_eq {s : Slice} (f : Char → Bool) (val : Char → Nat) (b : Nat) (p : s.Pos) (a : DigitAcc) :
    pushWhileAt f val b p a = ((p.rest.takeWhile f).foldl (fun a c => a.push b (val c)) a, dropWhileAt f p) := by
  rw [pushWhileAt, dropWhileAt]
  split
  · rename_i h
    subst h
    simp [rest_endPos]
  · rename_i h
    split
    · rename_i hf
      rw [pushWhileAt_eq f val b (p.next h), rest_next p h, List.takeWhile_cons_of_pos hf, List.foldl_cons]
    · rename_i hf
      rw [rest_next p h, List.takeWhile_cons_of_neg hf]
      rfl
termination_by p

/-- The characters from `p` to the end of the text, as digits in base `b` of the values that `val` gives them, after
those of `a`, if they all satisfy `f`. -/
@[inline] def pushAllAt? {s : Slice} (f : Char → Bool) (val : Char → Nat) (b : Nat) (p : s.Pos) (a : DigitAcc) :
    Option DigitAcc :=
  let x := pushWhileAt f val b p a
  if x.2 = s.endPos then some x.1 else none

theorem pushAllAt?_eq {s : Slice} (f : Char → Bool) (val : Char → Nat) (b : Nat) (p : s.Pos) (a : DigitAcc) :
    pushAllAt? f val b p a =
      if p.rest.all f then some (p.rest.foldl (fun a c => a.push b (val c)) a) else none := by
  simp only [pushAllAt?, pushWhileAt_eq]
  by_cases h : p.rest.all f = true
  · rw [ite_eq_left h, ite_eq_left (rest_eq_nil.mp (by rw [dropWhileAt_rest, dropWhile_eq_nil_iff]; exact h)),
      takeWhile_of_all h]
  · rw [ite_eq_right h, ite_eq_right fun e => h (dropWhile_eq_nil_iff.mp (by rw [← dropWhileAt_rest, e, rest_endPos]))]

/-- At most the first `k` characters from `p` on, as long as they satisfy `f`. -/
def takeWhileAt {s : Slice} (f : Char → Bool) (p : s.Pos) : Nat → List Char
  | 0 => []
  | k + 1 =>
    match next? p with
    | some (c, q) => if f c then c :: takeWhileAt f q k else []
    | none => []

theorem takeWhileAt_eq {s : Slice} (f : Char → Bool) (p : s.Pos) (k : Nat) :
    takeWhileAt f p k = (p.rest.takeWhile f).take k := by
  induction k generalizing p with
  | zero => simp [takeWhileAt]
  | succ k ih =>
    unfold takeWhileAt
    split
    · rename_i c q h
      rw [next?_some.mp h]
      by_cases hc : f c = true
      · rw [ite_eq_left hc, ih, List.takeWhile_cons_of_pos hc, List.take_succ_cons]
      · rw [ite_eq_right hc, List.takeWhile_cons_of_neg hc]
        rfl
    · rename_i h
      rw [next?_none.mp h]
      rfl

end Positions

/-! ### Bytes -/

/-- When the bytes of `b` from its byte `i` on, after the bytes that `st` holds, are not UTF-8: where and why they stop
being UTF-8, at the first byte that does not begin or go on with a character, or at the end, inside a character. -/
def utf8Stop (b : ByteArray) (i : Nat) (st : Utf8.State) : ReadError :=
  if h : i < b.size then
    match Utf8.step st b[i] with
    | none => ⟨i, (match st with | .idle => Refusal.lead | .pending .. => Refusal.continuation).message⟩
    | some (st', _) => utf8Stop b (i + 1) st'
  else ⟨i, Refusal.inside.message⟩
termination_by b.size - i

/-- The value that the bytes `b` hold as the text that `text` reads, or why `text` refuses it; when `b` is not UTF-8,
an error at the byte where it stops being UTF-8, with the reason that `Refusal` gives for it. -/
def readUtf8 (b : ByteArray) (text : String → Except ReadError Value) : Except ReadError Value :=
  match String.fromUTF8? b with
  | some s => text s
  | none => .error (utf8Stop b 0 .idle)

/-- Bytes read as a value exactly when they are the UTF-8 encoding of a text that holds it by `Text`, no deeper than
`d`, when `text` reads exactly the values that a text holds no deeper than `d`. -/
theorem readUtf8_iff {text : String → Except ReadError Value} {Text : List Char → Value → Prop} {d : Nat}
    {b : ByteArray} {v : Value} (h : ∀ {s w}, text s = .ok w ↔ Text s.toList w ∧ w.depth ≤ d) :
    readUtf8 b text = .ok v ↔ (∃ s, String.fromUTF8? b = some s ∧ Text s.toList v) ∧ v.depth ≤ d := by
  unfold readUtf8
  cases String.fromUTF8? b <;> simp [h]

end ExactJSON
