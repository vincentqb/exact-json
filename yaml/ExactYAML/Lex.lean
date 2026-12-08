module

public import ExactYAML.Grammar

/-!
The lexical functions that the reader runs: each in time linear in what it reads, or about so for the digits of a
number, and without deep recursion, and each equal to a function of `ExactYAML.Grammar`, which measures its input at
each line, recurses once a character, or multiplies once a digit.
-/

@[expose] public section

namespace ExactJSON.YAML

theorem dropWhile_length_le (p : Char → Bool) (s : List Char) : (s.dropWhile p).length ≤ s.length :=
  (List.dropWhile_suffix p).length_le

theorem restOfLine?_length {sol : Bool} {s r : List Char} (h : restOfLine? sol s = some r) (hs : s ≠ []) :
    r.length < s.length := by
  unfold restOfLine? at h
  have hd := dropWhile_length_le white s
  have hpos : 0 < s.length := List.length_pos_iff.mpr hs
  split at h
  · rename_i u hu
    split at h
    · rcases lineEnd?_length h with h' | ⟨-, rfl⟩
      · have := dropWhile_length_le nbChar u
        rw [hu] at hd
        simp only [List.length_cons] at hd
        omega
      · simpa using hpos
    · cases h
  · rcases lineEnd?_length h with h' | ⟨-, rfl⟩
    · omega
    · simpa using hpos

theorem restOfLine?_length_le {sol : Bool} {s r : List Char} (h : restOfLine? sol s = some r) :
    r.length ≤ s.length := by
  cases s with
  | nil =>
    simp only [restOfLine?, List.dropWhile_nil, lineEnd?, Option.some.injEq] at h
    simp [← h]
  | cons c t => exact Nat.le_of_lt (restOfLine?_length h (List.cons_ne_nil c t))

/-- `commentLines`: the input after its blank and comment lines. -/
def skipLines (s : List Char) : List Char :=
  match s with
  | [] => []
  | c :: t =>
    match _h : restOfLine? true (c :: t) with
    | some r => skipLines r
    | none => c :: t
termination_by s.length
decreasing_by exact restOfLine?_length _h (List.cons_ne_nil c t)

theorem skipLines_eq (s : List Char) : skipLines s = commentLines s := by
  match s with
  | [] => rw [skipLines, commentLines]; simp [restOfLine?, lineEnd?]
  | c :: t =>
    rw [skipLines, commentLines]
    split
    · rename_i r h
      simp only [h]
      rw [ite_eq_left (restOfLine?_length h (List.cons_ne_nil c t)), skipLines_eq r]
    · rename_i h
      simp only [h]
termination_by s.length
decreasing_by exact restOfLine?_length ‹_› (List.cons_ne_nil c t)

/-- `separate?`. -/
def separateF? (n : Int) (s : List Char) : Option (List Char) :=
  match restOfLine? false s with
  | some r => linePrefix? n (skipLines r)
  | none => if s.head?.any white then some (s.dropWhile white) else none

/-- `sep`. -/
def sepF (n : Int) (s : List Char) : List Char := (separateF? n s).getD s

theorem separateF?_eq (n : Int) (s : List Char) : separateF? n s = separate? n s := by
  cases h : restOfLine? false s <;> simp [separateF?, separate?, h, skipLines_eq]

theorem sepF_eq (n : Int) (s : List Char) : sepF n s = sep n s := by
  simp only [sepF, sep, separateF?_eq]

/-- `plainRest` after the text `acc`, reversed. -/
def plainLoop (inFlow : Bool) (s acc : List Char) : List Char × List Char :=
  match _h : s.dropWhile white with
  | c :: u =>
    if (plainSafe inFlow c && c != ':' && c != '#') || (c == '#' && !s.head?.any white) ||
        (c == ':' && u.head?.any (plainSafe inFlow)) then
      plainLoop inFlow u (c :: ((s.takeWhile white).reverse ++ acc))
    else (acc.reverse, s)
  | [] => (acc.reverse, s)
termination_by s.length
decreasing_by
  have := dropWhile_length_le white s
  rw [_h] at this
  simp only [List.length_cons] at this
  omega

/-- `plain?`. -/
def plainF? (inFlow : Bool) : List Char → Option (List Char × List Char)
  | c :: s => if plainFirst inFlow (c :: s) then some (plainLoop inFlow s [c]) else none
  | [] => none

/-- `singleQuoted?` after the text `acc`, reversed, and `k` characters: the text, the rest, and the characters
read. -/
def singleLoop : List Char → List Char → Nat → Option (List Char × List Char × Nat)
  | '\'' :: '\'' :: r, acc, k => singleLoop r ('\'' :: acc) (k + 2)
  | '\'' :: r, acc, k => some (acc.reverse, r, k + 1)
  | c :: r, acc, k => if jsonChar c then singleLoop r (c :: acc) (k + 1) else none
  | [], _, _ => none

/-- `doubleQuoted?` after the text `acc`, reversed, and `k` characters: the text, the rest, and the characters
read. -/
def doubleLoop : List Char → List Char → Nat → Option (List Char × List Char × Nat)
  | '"' :: r, acc, k => some (acc.reverse, r, k + 1)
  | '\\' :: 'x' :: a :: b :: r, acc, k =>
    match Rfc8259.hexValue? a, Rfc8259.hexValue? b with
    | some x, some y => doubleLoop r (Char.ofNat (x * 16 + y) :: acc) (k + 4)
    | _, _ => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r, acc, k =>
    match Rfc8259.hex4? a b c d with
    | some u =>
      if u < 0xD800 ∨ 0xE000 ≤ u then doubleLoop r (Char.ofNat u :: acc) (k + 6)
      else if u < 0xDC00 then
        match r with
        | '\\' :: 'u' :: e :: f :: g :: h :: r' =>
          match Rfc8259.hex4? e f g h with
          | some l =>
            if 0xDC00 ≤ l ∧ l < 0xE000 then
              doubleLoop r' (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)) :: acc) (k + 12)
            else none
          | none => none
        | _ => none
      else none
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r, acc, k =>
    match Rfc8259.hex4? a b c d, Rfc8259.hex4? e f g h with
    | some x, some y =>
      if x * 0x10000 + y < 0xD800 ∨ (0xE000 ≤ x * 0x10000 + y ∧ x * 0x10000 + y ≤ 0x10FFFF) then
        doubleLoop r (Char.ofNat (x * 0x10000 + y) :: acc) (k + 10)
      else none
    | _, _ => none
  | '\\' :: e :: r, acc, k =>
    match escape? e with
    | some c => doubleLoop r (c :: acc) (k + 2)
    | none => none
  | c :: r, acc, k => if jsonChar c && c != '\\' then doubleLoop r (c :: acc) (k + 1) else none
  | [], _, _ => none

/-- `quoted?`, and the characters it reads. -/
def quotedN? : List Char → Option (List Char × List Char × Nat)
  | '\'' :: s => singleLoop s [] 1
  | '"' :: s => doubleLoop s [] 1
  | _ => none

/-- `quoted?`. -/
def quotedF? (s : List Char) : Option (List Char × List Char) := (quotedN? s).map fun p => (p.1, p.2.1)

/-- `digitsIn base ds`, by halves: in time quasi-linear in the number of digits. -/
def digitsInF (base : Nat) (ds : List Char) : Option Nat :=
  if ds.length ≤ 64 then digitsIn base ds
  else
    let k := ds.length / 2
    (digitsInF base (ds.take (ds.length - k))).bind fun a =>
      (digitsInF base (ds.drop (ds.length - k))).map fun b => a * base ^ k + b
termination_by ds.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- `based? t`, with `digitsInF`. -/
def basedF? : List Char → Option Value
  | '0' :: 'o' :: d :: ds => (digitsInF 8 (d :: ds)).map fun n => .integer n
  | '0' :: 'x' :: d :: ds => (digitsInF 16 (d :: ds)).map fun n => .integer n
  | _ => none

/-- `resolve t`, with `basedF?`. -/
def resolveF (t : List Char) : Option Value :=
  if [['~'], ['n', 'u', 'l', 'l'], ['N', 'u', 'l', 'l'], ['N', 'U', 'L', 'L']].contains t then some .null
  else if [['t', 'r', 'u', 'e'], ['T', 'r', 'u', 'e'], ['T', 'R', 'U', 'E']].contains t then some (.boolean true)
  else if [['f', 'a', 'l', 's', 'e'], ['F', 'a', 'l', 's', 'e'], ['F', 'A', 'L', 'S', 'E']].contains t then
    some (.boolean false)
  else if special t then none
  else some (((basedF? t).or (decimal? t)).getD (.string (String.ofList t)))

/-- The `:` after the key of a block mapping entry, `k` characters of the entry read: the key and the rest after
the `:`, if the key and the white space after it are at most 1024 characters. -/
def keyColon? (key : String) (r : List Char) (k : Nat) : Option (String × List Char) :=
  match r.dropWhile white with
  | ':' :: u => if k + (r.takeWhile white).length ≤ 1024 then some (key, u) else none
  | _ => none

/-- The key of a block mapping entry at the head of `s` (`blockKey?`), the white space and the `:` after it, of at
most 1024 characters before the `:`: the key and the rest after the `:`. -/
def mapKey? (s : List Char) : Option (String × List Char) :=
  match quotedN? s with
  | some (t, r, k) => keyColon? (String.ofList t) r k
  | none =>
    match plainF? false s with
    | some (t, r) =>
      match resolveF t with
      | some (.string key) => keyColon? key r t.length
      | _ => none
    | none => none

/-- `literalLines` after the text `acc`, reversed, and whether a line of text came before. -/
def literalLoop (ind : Nat) (s acc : List Char) (text : Bool) : Option (List Char × Bool × List Char) :=
  match _h : line s with
  | (l, some r) =>
    if l.length ≤ ind ∧ l.all (· == ' ') then literalLoop ind r ('\n' :: acc) text
    else if ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar then
      literalLoop ind r ('\n' :: ((l.drop ind).reverse ++ acc)) true
    else some (acc.reverse, text, s)
  | (l, none) =>
    if l ≠ [] ∧ ((l.length ≤ ind ∧ l.all (· == ' ')) ∨ (ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar))
    then none
    else some (acc.reverse, text, s)
termination_by s.length
decreasing_by all_goals exact line_length _h

/-- `trail`. -/
def trailF (ind : Nat) (s : List Char) : List Char :=
  if indentOf s < ind ∧ (s.drop (indentOf s)).head? = some '#' then
    match restOfLine? true s with
    | some r => skipLines r
    | none => s
  else s

/-- `literal?`. -/
def literalF? (n : Int) (s : List Char) : Option (String × List Char) := do
  let u ← restOfLine? false (header s).2.2
  let ind ← match (header s).1 with
    | some m => if 0 ≤ n then some (n.toNat + m) else none
    | none => detect n u 0
  let lines ← literalLoop ind u [] false
  return (String.ofList (chomp (header s).2.1 lines.1 lines.2.1), trailF ind lines.2.2)

/-- `splitDocument` after the input `acc`, reversed. -/
def splitLoop : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\r' :: '\n' :: r, acc => if marker r then (('\n' :: '\r' :: acc).reverse, r) else splitLoop r ('\n' :: '\r' :: acc)
  | '\r' :: r, acc => if marker r then (('\r' :: acc).reverse, r) else splitLoop r ('\r' :: acc)
  | '\n' :: r, acc => if marker r then (('\n' :: acc).reverse, r) else splitLoop r ('\n' :: acc)
  | c :: r, acc => splitLoop r (c :: acc)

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

private theorem plainLoop_cons {inFlow : Bool} {s acc u : List Char} {c : Char} (h : s.dropWhile white = c :: u) :
    plainLoop inFlow s acc = if plainGoes inFlow s c u then
      plainLoop inFlow u (c :: ((s.takeWhile white).reverse ++ acc)) else (acc.reverse, s) := by
  rw [plainLoop]
  split
  · rename_i h'
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

private theorem plainLoop_nil {inFlow : Bool} {s acc : List Char} (h : s.dropWhile white = []) :
    plainLoop inFlow s acc = (acc.reverse, s) := by
  rw [plainLoop]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rfl

theorem plainLoop_eq (inFlow : Bool) (s acc : List Char) :
    plainLoop inFlow s acc = (acc.reverse ++ (plainRest inFlow s).1, (plainRest inFlow s).2) := by
  cases h : s.dropWhile white with
  | nil => rw [plainLoop_nil h, plainRest_nil h]; simp
  | cons c u =>
    rw [plainLoop_cons h, plainRest_cons h]
    split
    · rw [plainLoop_eq inFlow u]
      simp
    · simp
termination_by s.length
decreasing_by
  have := dropWhile_length_le white s
  rw [h] at this
  simp only [List.length_cons] at this
  omega

theorem plainF?_eq (inFlow : Bool) (s : List Char) : plainF? inFlow s = plain? inFlow s := by
  cases s with
  | nil => rfl
  | cons c t =>
    simp only [plainF?, plain?, plainLoop_eq]
    simp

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

theorem singleLoop_eq (s acc : List Char) (k : Nat) :
    singleLoop s acc k = (singleQuoted? s).map fun p => (acc.reverse ++ p.1, p.2, k + (s.length - p.2.length)) := by
  fun_induction singleLoop s acc k with
  | case1 r acc k ih =>
    rw [ih]
    simp only [singleQuoted?]
    cases hq : singleQuoted? r with
    | none => rfl
    | some p =>
      have := singleQuoted?_length hq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.reverse_cons, List.length_cons]
      refine ⟨by simp, trivial, by omega⟩
  | case2 r acc k hr =>
    simp_all [singleQuoted?]
  | case3 c r acc k h1 h2 hc ih =>
    rw [ih]
    rw [singleQuoted?.eq_3 _ _ (by simpa using h1) (by simpa using h2), ite_eq_left hc]
    cases hq : singleQuoted? r with
    | none => rfl
    | some p =>
      have := singleQuoted?_length hq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.reverse_cons, List.length_cons]
      refine ⟨by simp, trivial, by omega⟩
  | case4 c r acc k h1 h2 hc =>
    rw [singleQuoted?.eq_3 _ _ (by simpa using h1) (by simpa using h2), ite_eq_right hc]
    rfl
  | case5 => rfl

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

theorem map_consText {c : Char} {o : Option (List Char × List Char)} {acc : List Char} {k n m : Nat}
    (ho : ∀ p, o = some p → p.2.length < m) :
    o.map (fun p => ((c :: acc).reverse ++ p.1, p.2, k + n + (m - p.2.length))) =
      (consText c o).map (fun p => (acc.reverse ++ p.1, p.2, k + (m + n - p.2.length))) := by
  cases o with
  | none => rfl
  | some p =>
    have := ho p rfl
    simp only [consText, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.reverse_cons]
    refine ⟨by simp, trivial, by omega⟩

set_option linter.unusedSimpArgs false in
theorem doubleLoop_eq (s acc : List Char) (k : Nat) :
    doubleLoop s acc k = (doubleQuoted? s).map fun p => (acc.reverse ++ p.1, p.2, k + (s.length - p.2.length)) := by
  fun_induction doubleLoop s acc k
  all_goals first
    | (simp only [doubleQuoted?]; done)
    | (simp_all [doubleQuoted?]; done)
    | (simp [doubleQuoted?, *]; done)
    | (rename_i ih
       rw [ih]
       simp only [doubleQuoted?, *, true_or, or_true, and_self, false_or, or_false, ite_true,
         ite_false, not_false_eq_true, and_true, true_and]
       simp only [List.length_cons]
       rw [map_consText (fun p hp => doubleQuoted?_length hp)]
       done)

theorem quotedN?_eq (s : List Char) :
    quotedN? s = (quoted? s).map fun p => (p.1, p.2, s.length - p.2.length) := by
  unfold quotedN? quoted?
  split
  · rename_i t
    simp only [singleLoop_eq]
    cases h : singleQuoted? t with
    | none => rfl
    | some p =>
      have := singleQuoted?_length h
      simp only [Option.map_some, List.reverse_nil, List.nil_append, List.length_cons, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega
  · rename_i t
    simp only [doubleLoop_eq]
    cases h : doubleQuoted? t with
    | none => rfl
    | some p =>
      have := doubleQuoted?_length h
      simp only [Option.map_some, List.reverse_nil, List.nil_append, List.length_cons, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega
  · split <;> simp_all

theorem quotedF?_eq (s : List Char) : quotedF? s = quoted? s := by
  rw [quotedF?, quotedN?_eq]
  cases quoted? s <;> rfl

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

private theorem keyColon?_some {key key' : String} {r u : List Char} {k : Nat} :
    keyColon? key r k = some (key', u) ↔
      key = key' ∧ r.dropWhile white = ':' :: u ∧ k + (r.takeWhile white).length ≤ 1024 := by
  unfold keyColon?
  split
  · rename_i u' h
    rw [h]
    by_cases hk : k + (r.takeWhile white).length ≤ 1024
    · simp [hk, eq_comm]
    · simp [hk]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun _ h' => absurd h' (h u)

private theorem colon_count {s r u : List Char} (hr : r.length ≤ s.length) (h : r.dropWhile white = ':' :: u) :
    s.length - r.length + (r.takeWhile white).length = s.length - (':' :: u).length := by
  have e := congrArg List.length (List.takeWhile_append_dropWhile (p := white) (l := r))
  rw [List.length_append, h] at e
  omega

/-- `digitsIn` on the digits `ds` after digits of value `x`. -/
theorem digitsIn_from (base : Nat) (ds : List Char) (x : Nat) :
    ds.foldlM (fun n c => (Rfc8259.hexValue? c).bind fun d => if d < base then some (n * base + d) else none) x =
      (digitsIn base ds).map fun b => x * base ^ ds.length + b := by
  induction ds generalizing x with
  | nil => simp [digitsIn]
  | cons c cs ih =>
    simp only [digitsIn, List.foldlM_cons] at ih ⊢
    cases hc : Rfc8259.hexValue? c with
    | none => simp
    | some d =>
      by_cases hd : d < base
      · simp only [Option.bind_some, hd, ite_true]
        show (List.foldlM _ (x * base + d) cs) = Option.map _ (List.foldlM _ (0 * base + d) cs)
        rw [ih (x * base + d), ih (0 * base + d), Option.map_map]
        congr 1
        funext b
        simp only [Function.comp, List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul]
        rw [Nat.mul_assoc, Nat.mul_comm base, Nat.add_assoc]
      · simp [hd]

theorem digitsIn_append (base : Nat) (l₁ l₂ : List Char) :
    digitsIn base (l₁ ++ l₂) =
      (digitsIn base l₁).bind fun a => (digitsIn base l₂).map fun b => a * base ^ l₂.length + b := by
  rw [digitsIn, List.foldlM_append]
  show Option.bind _ _ = _
  congr 1
  funext a
  exact digitsIn_from base l₂ a

private theorem digitsInF_eq' (base : Nat) :
    ∀ (n : Nat) (ds : List Char), ds.length = n → digitsInF base ds = digitsIn base ds := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ds hn
    rw [digitsInF]
    split
    · rfl
    · rename_i h
      dsimp only
      rw [ih _ (by simp only [List.length_take]; omega) _ rfl, ih _ (by simp only [List.length_drop]; omega) _ rfl]
      conv => rhs; rw [← List.take_append_drop (ds.length - ds.length / 2) ds]
      rw [digitsIn_append, List.length_drop, show ds.length - (ds.length - ds.length / 2) = ds.length / 2 by omega]

theorem digitsInF_eq (base : Nat) (ds : List Char) : digitsInF base ds = digitsIn base ds :=
  digitsInF_eq' base _ ds rfl

theorem basedF?_eq (t : List Char) : basedF? t = based? t := by
  unfold basedF? based?
  split <;> simp only [digitsInF_eq]

theorem resolveF_eq (t : List Char) : resolveF t = resolve t := by
  simp only [resolveF, resolve, basedF?_eq]

/-- What `mapKey?` reads, as MapEntry states it. -/
theorem mapKey?_some {s u : List Char} {key : String} :
    mapKey? s = some (key, u) ↔
      ∃ t, blockKey? s = some (key, t) ∧ t.dropWhile white = ':' :: u ∧ s.length - (':' :: u).length ≤ 1024 := by
  unfold mapKey? blockKey?
  simp only [resolveF_eq]
  rw [quotedN?_eq, plainF?_eq]
  cases hq : quoted? s with
  | some p =>
    obtain ⟨t, r⟩ := p
    have hr := Nat.le_of_lt (quoted?_length hq)
    simp only [Option.map_some, keyColon?_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h, hk⟩
      exact ⟨r, ⟨rfl, rfl⟩, h, by rw [← colon_count hr h]; exact hk⟩
    · rintro ⟨t', ⟨rfl, rfl⟩, h, hk⟩
      exact ⟨rfl, h, by rw [colon_count hr h]; exact hk⟩
  | none =>
    simp only [Option.map_none]
    cases hp : plain? false s with
    | none => simp
    | some p =>
      obtain ⟨t, r⟩ := p
      obtain ⟨hs, -⟩ := plain?_append hp
      have hr : r.length ≤ s.length := by rw [hs, List.length_append]; omega
      have ht : t.length = s.length - r.length := by rw [hs, List.length_append]; omega
      cases hres : resolve t with
      | none => simp [hres]
      | some v =>
        cases v with
        | string k =>
          simp only [hres]
          rw [keyColon?_some, ht]
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, h, hc⟩
            exact ⟨r, ⟨rfl, rfl⟩, h, by rw [← colon_count hr h]; exact hc⟩
          · rintro ⟨t', ⟨rfl, rfl⟩, h, hc⟩
            exact ⟨rfl, h, by rw [colon_count hr h]; exact hc⟩
        | _ => simp [hres]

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

private theorem literalLoop_some {ind : Nat} {s l r acc : List Char} {text : Bool} (h : line s = (l, some r)) :
    literalLoop ind s acc text =
      if l.length ≤ ind ∧ l.all (· == ' ') then literalLoop ind r ('\n' :: acc) text
      else if ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar then
        literalLoop ind r ('\n' :: ((l.drop ind).reverse ++ acc)) true
      else some (acc.reverse, text, s) := by
  rw [literalLoop]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

private theorem literalLoop_none {ind : Nat} {s l acc : List Char} {text : Bool} (h : line s = (l, none)) :
    literalLoop ind s acc text =
      if l ≠ [] ∧ ((l.length ≤ ind ∧ l.all (· == ' ')) ∨ (ind < l.length ∧ (l.take ind).all (· == ' ') ∧ l.all nbChar))
      then none else some (acc.reverse, text, s) := by
  rw [literalLoop]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i h'
    rw [h] at h'
    cases h'
    rfl

theorem literalLoop_eq (ind : Nat) (s acc : List Char) (text : Bool) :
    literalLoop ind s acc text = (literalLines ind s).map fun p => (acc.reverse ++ p.1, text || p.2.1, p.2.2) := by
  cases h : line s with
  | mk l o =>
    cases o with
    | none =>
      rw [literalLoop_none h, literalLines_none h]
      split <;> simp
    | some r =>
      rw [literalLoop_some h, literalLines_some h]
      split
      · rw [literalLoop_eq ind r, Option.map_map]
        congr 1
        funext p
        simp
      · split
        · rw [literalLoop_eq ind r, Option.map_map]
          congr 1
          funext p
          simp
        · simp
termination_by s.length
decreasing_by all_goals exact line_length h

theorem trailF_eq (ind : Nat) (s : List Char) : trailF ind s = trail ind s := by
  cases h : restOfLine? true s <;> simp [trailF, trail, h, skipLines_eq]

private theorem map_literalLines (o : Option (List Char × Bool × List Char)) :
    o.map (fun p => ([].reverse ++ p.1, false || p.2.1, p.2.2)) = o := by
  cases o <;> rfl

theorem literalF?_eq (n : Int) (s : List Char) : literalF? n s = literal? n s := by
  simp only [literalF?, literal?, literalLoop_eq, trailF_eq, map_literalLines]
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

private theorem take_sub (p r : List Char) : (p ++ r).take ((p ++ r).length - r.length) = p := by
  simp

private theorem splitLoop_text : ∀ (l t acc : List Char), (∀ c ∈ l, breakChar c = false) →
    splitLoop (l ++ t) acc = splitLoop t (l.reverse ++ acc)
  | [], _, _, _ => rfl
  | c :: l, t, acc, hl => by
    have hc := hl c List.mem_cons_self
    have h1 : c ≠ '\r' := by rintro rfl; simp [breakChar] at hc
    have h2 : c ≠ '\n' := by rintro rfl; simp [breakChar] at hc
    rw [List.cons_append, splitLoop.eq_5 acc c _ (fun _ h _ => h1 h) h1 h2,
      splitLoop_text l t (c :: acc) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    simp

theorem splitLoop_eq (s acc : List Char) :
    splitLoop s acc = (acc.reverse ++ (splitDocument s).1, (splitDocument s).2) := by
  have hl : ∀ c ∈ s.takeWhile (!breakChar ·), breakChar c = false := fun c hc => by
    have := List.all_eq_true.mp (List.all_takeWhile (p := (!breakChar ·)) (l := s)) c hc
    simpa using this
  have hs := List.takeWhile_append_dropWhile (p := (!breakChar ·)) (l := s)
  have hline : line s = (s.takeWhile (!breakChar ·), lineBreak? (s.dropWhile (!breakChar ·))) := rfl
  have hhead := List.head?_dropWhile_not (!breakChar ·) s
  generalize s.takeWhile (!breakChar ·) = l at hl hs hline
  generalize s.dropWhile (!breakChar ·) = d at hs hline hhead
  subst hs
  rw [splitLoop_text l d acc hl]
  have key : ∀ brk r, d = brk ++ r → lineBreak? d = some r →
      splitLoop d (l.reverse ++ acc) = (if marker r then ((brk.reverse ++ (l.reverse ++ acc)).reverse, r)
        else splitLoop r (brk.reverse ++ (l.reverse ++ acc))) →
      splitLoop d (l.reverse ++ acc) = (acc.reverse ++ (splitDocument (l ++ d)).1, (splitDocument (l ++ d)).2) := by
    intro brk r hd hb hloop
    have hlen : r.length < (l ++ d).length := by
      have := line_length (s := l ++ d) (l := l) (r := r) (by rw [hline, hb])
      exact this
    rw [splitDocument_some (by rw [hline, hb]), hloop]
    have htake : (l ++ d).take ((l ++ d).length - r.length) = l ++ brk := by
      rw [hd, ← List.append_assoc, take_sub]
    rw [htake]
    split
    · simp
    · rw [splitLoop_eq r]
      simp
  match d, hhead with
  | [], _ =>
    rw [splitDocument_none (by simpa [lineBreak?] using hline)]
    simp [splitLoop]
  | c :: r, h =>
    have hc : breakChar c = true := by simpa using h
    by_cases h1 : c = '\r'
    · subst h1
      cases r with
      | nil => exact key ['\r'] [] rfl rfl (by rw [splitLoop.eq_3 _ _ (by intro _ h; cases h)]; rfl)
      | cons c2 r2 =>
        by_cases h2 : c2 = '\n'
        · subst h2
          exact key ['\r', '\n'] r2 rfl rfl (by rw [splitLoop.eq_2]; rfl)
        · exact key ['\r'] (c2 :: r2) rfl (by simp [lineBreak?, h2])
            (by rw [splitLoop.eq_3 _ _ (fun _ h => h2 (List.cons.inj h).1)]; rfl)
    · have h2 : c = '\n' := by
        simp only [breakChar, Bool.or_eq_true, beq_iff_eq] at hc
        exact hc.resolve_right h1
      subst h2
      exact key ['\n'] r rfl rfl (by rw [splitLoop.eq_4]; rfl)
termination_by s.length
decreasing_by all_goals (rw [List.takeWhile_append_dropWhile] at hlen; exact hlen)

/-! ### What the lexical functions leave of their input -/

theorem commentLines_length (s : List Char) : (commentLines s).length ≤ s.length := by
  rw [commentLines]
  split
  · split
    · rename_i r _ h
      have := commentLines_length r
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by s.length
decreasing_by assumption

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

theorem mapKey?_length {s u : List Char} {key : String} (h : mapKey? s = some (key, u)) : u.length < s.length := by
  obtain ⟨t, ht, hd, -⟩ := mapKey?_some.mp h
  have h1 := blockKey?_length ht
  have h2 := dropWhile_length_le white t
  rw [hd, List.length_cons] at h2
  omega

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

theorem skipLines_length (s : List Char) : (skipLines s).length ≤ s.length := by
  rw [skipLines_eq]
  exact commentLines_length s

theorem sepF_length (n : Int) (s : List Char) : (sepF n s).length ≤ s.length := by
  rw [sepF_eq]
  exact sep_length n s

theorem sepF_lt {n : Int} {s r : List Char} {c : Char} (h : sepF n s = c :: r) : r.length < s.length := by
  have := sepF_length n s
  rw [h, List.length_cons] at this
  omega

theorem separateF?_length {n : Int} {s t : List Char} (h : separateF? n s = some t) : t.length ≤ s.length := by
  rw [separateF?_eq] at h
  exact separate?_length h

theorem quotedF?_length {s t r : List Char} (h : quotedF? s = some (t, r)) : r.length < s.length := by
  rw [quotedF?_eq] at h
  exact quoted?_length h

theorem plainF?_length {inFlow : Bool} {s t r : List Char} (h : plainF? inFlow s = some (t, r)) :
    r.length < s.length := by
  rw [plainF?_eq] at h
  obtain ⟨hs, hne⟩ := plain?_append h
  rw [hs, List.length_append]
  have := List.length_pos_iff.mpr hne
  omega

theorem literalF?_length {n : Int} {s r : List Char} {text : String} (h : literalF? n s = some (text, r)) :
    r.length ≤ s.length := by
  rw [literalF?_eq] at h
  exact literal?_length h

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

end ExactJSON.YAML

end
