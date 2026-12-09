module

public import ExactTOML.Grammar

/-!
The lexical functions that the reader runs: each in time linear in what it reads, or about so for the digits of a
number, and without deep recursion, and each equal to a function of `ExactTOML.Grammar`, which recurses once a
character, or multiplies once a digit.
-/

@[expose] public section

namespace ExactJSON.TOML

/-! ### Strings -/

/-- `basicString?` after the text `acc`, reversed. -/
def basicLoop : List Char → List Char → Option (List Char × List Char)
  | '"' :: r, acc => some (acc.reverse, r)
  | '\\' :: 'x' :: a :: b :: r, acc =>
    match codePoint? [a, b] with
    | some c => basicLoop r (c :: acc)
    | none => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r, acc =>
    match codePoint? [a, b, c, d] with
    | some x => basicLoop r (x :: acc)
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r, acc =>
    match codePoint? [a, b, c, d, e, f, g, h] with
    | some x => basicLoop r (x :: acc)
    | none => none
  | '\\' :: e :: r, acc =>
    match escape? e with
    | some c => basicLoop r (c :: acc)
    | none => none
  | c :: r, acc => if basicUnescaped c then basicLoop r (c :: acc) else none
  | [], _ => none

/-- `literalString?` after the text `acc`, reversed. -/
def literalLoop : List Char → List Char → Option (List Char × List Char)
  | '\'' :: r, acc => some (acc.reverse, r)
  | c :: r, acc => if literalChar c then literalLoop r (c :: acc) else none
  | [], _ => none

/-- `mlBasicBody?` after the text `acc`, reversed. -/
def mlBasicLoop (s acc : List Char) : Option (List Char × List Char) :=
  match s with
  | '"' :: '"' :: '"' :: '"' :: '"' :: r => some (acc.reverse ++ ['"', '"'], r)
  | '"' :: '"' :: '"' :: '"' :: r => some (acc.reverse ++ ['"'], r)
  | '"' :: '"' :: '"' :: r => some (acc.reverse, r)
  | '\\' :: 'x' :: a :: b :: r =>
    match codePoint? [a, b] with
    | some c => mlBasicLoop r (c :: acc)
    | none => none
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match codePoint? [a, b, c, d] with
    | some x => mlBasicLoop r (x :: acc)
    | none => none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    match codePoint? [a, b, c, d, e, f, g, h] with
    | some x => mlBasicLoop r (x :: acc)
    | none => none
  | '\\' :: e :: r =>
    match escape? e with
    | some c => mlBasicLoop r (c :: acc)
    | none =>
      match _h : newline? (ws (e :: r)) with
      | some t => mlBasicLoop (wsNewlines t) acc
      | none => none
  | '\n' :: r => mlBasicLoop r ('\n' :: acc)
  | '\r' :: '\n' :: r => mlBasicLoop r ('\n' :: acc)
  | c :: r => if c == '"' || basicUnescaped c then mlBasicLoop r (c :: acc) else none
  | [] => none
termination_by s.length
decreasing_by
  all_goals try (simp only [List.length_cons]; omega)
  have := newline?_length _h
  have := ws_length (e :: r)
  have := wsNewlines_length t
  simp only [List.length_cons] at *
  omega

/-- `mlLiteralBody?` after the text `acc`, reversed. -/
def mlLiteralLoop : List Char → List Char → Option (List Char × List Char)
  | '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: r, acc => some (acc.reverse ++ ['\'', '\''], r)
  | '\'' :: '\'' :: '\'' :: '\'' :: r, acc => some (acc.reverse ++ ['\''], r)
  | '\'' :: '\'' :: '\'' :: r, acc => some (acc.reverse, r)
  | '\n' :: r, acc => mlLiteralLoop r ('\n' :: acc)
  | '\r' :: '\n' :: r, acc => mlLiteralLoop r ('\n' :: acc)
  | c :: r, acc => if c == '\'' || literalChar c then mlLiteralLoop r (c :: acc) else none
  | [], _ => none

/-- `string?`, with the loops. -/
def stringF? : List Char → Option (List Char × List Char)
  | '"' :: '"' :: '"' :: r => mlBasicLoop ((newline? r).getD r) []
  | '"' :: r => basicLoop r []
  | '\'' :: '\'' :: '\'' :: r => mlLiteralLoop ((newline? r).getD r) []
  | '\'' :: r => literalLoop r []
  | _ => none

/-- `simpleKey?`, with the loops. -/
def simpleKeyF? (s : List Char) : Option (String × List Char) :=
  match s with
  | '"' :: r => (basicLoop r []).map fun p => (String.ofList p.1, p.2)
  | '\'' :: r => (literalLoop r []).map fun p => (String.ofList p.1, p.2)
  | _ =>
    if (s.takeWhile unquotedKeyChar).isEmpty then none
    else some (String.ofList (s.takeWhile unquotedKeyChar), s.dropWhile unquotedKeyChar)

/-! ### Numbers -/

/-- `moreDigits ok` after the digits `acc`, reversed. -/
def digitsLoop (ok : Char → Bool) : List Char → List Char → List Char × List Char
  | '_' :: c :: r, acc => if ok c then digitsLoop ok r (c :: acc) else (acc.reverse, '_' :: c :: r)
  | c :: r, acc => if ok c then digitsLoop ok r (c :: acc) else (acc.reverse, c :: r)
  | [], acc => (acc.reverse, [])

/-- `digits? ok`, with the loop. -/
def digitsF? (ok : Char → Bool) : List Char → Option (List Char × List Char)
  | c :: r => if ok c then some (digitsLoop ok r [c]) else none
  | [] => none

/-- `baseValue base ds`, by halves: in time quasi-linear in the number of digits. -/
def baseValueF (base : Nat) (ds : List Char) : Nat :=
  if ds.length ≤ 64 then baseValue base ds
  else
    let k := ds.length / 2
    baseValueF base (ds.take (ds.length - k)) * base ^ k + baseValueF base (ds.drop (ds.length - k))
termination_by ds.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- `prefixed?`, with the loop and `baseValueF`. -/
def prefixedF? : List Char → Option (Value × List Char)
  | '0' :: 'x' :: r =>
    (digitsF? (fun c => (Rfc8259.hexValue? c).isSome) r).map fun p => (.integer (baseValueF 16 p.1), p.2)
  | '0' :: 'o' :: r => (digitsF? (fun c => '0' ≤ c && c ≤ '7') r).map fun p => (.integer (baseValueF 8 p.1), p.2)
  | '0' :: 'b' :: r => (digitsF? (fun c => c == '0' || c == '1') r).map fun p => (.integer (baseValueF 2 p.1), p.2)
  | _ => none

/-- `unsignedDec?`, with the loop. -/
def unsignedDecF? : List Char → Option (List Char × List Char)
  | '0' :: r => some (['0'], r)
  | c :: r => if '1' ≤ c && c ≤ '9' then some (digitsLoop Char.isDigit r [c]) else none
  | [] => none

/-- `decimal?`, with the loops. -/
def decimalF? (s : List Char) : Option (Value × List Char) := do
  let (whole, r) ← unsignedDecF? (sign s).2
  let (fraction, r) ← match r with
    | '.' :: t => (digitsF? Char.isDigit t).map fun p => (some p.1, p.2)
    | _ => some (none, r)
  let (exponent, r) ← match r with
    | e :: t =>
      if e == 'e' || e == 'E' then
        (digitsF? Char.isDigit (sign t).2).map fun p =>
          (some (if (sign t).1 then -(Rfc8259.digitsValue p.1 : Int) else Rfc8259.digitsValue p.1), p.2)
      else some (none, r)
    | [] => some (none, [])
  return (Rfc8259.numberOf (sign s).1 whole fraction exponent, r)

/-- `scalar?`, with the fast functions. -/
def scalarF? (s : List Char) : Option (Value × List Char) :=
  match stringF? s, s with
  | some (t, r), _ => some (.string (String.ofList t), r)
  | none, 't' :: 'r' :: 'u' :: 'e' :: r => some (.boolean true, r)
  | none, 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.boolean false, r)
  | none, _ =>
    match dateTime? s with
    | some (d, r) => some (.string d.text, r)
    | none => (prefixedF? s).or (decimalF? s)

/-! ### Equal to the grammar's functions -/

theorem consText_eq_some {c : Char} {o : Option (List Char × List Char)} {t r : List Char}
    (h : consText c o = some (t, r)) : ∃ t', o = some (t', r) ∧ t = c :: t' := by
  cases o with
  | none => cases h
  | some p =>
    simp only [consText, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.1, by rw [← h.2], h.1.symm⟩

theorem map_consText (c : Char) (o : Option (List Char × List Char)) (acc : List Char) :
    (consText c o).map (fun p => (acc.reverse ++ p.1, p.2)) = o.map (fun p => ((c :: acc).reverse ++ p.1, p.2)) := by
  cases o <;> simp [consText]

set_option linter.unusedSimpArgs false in
theorem basicLoop_eq (s acc : List Char) :
    basicLoop s acc = (basicString? s).map fun p => (acc.reverse ++ p.1, p.2) := by
  fun_induction basicLoop s acc
  all_goals first
    | (simp only [basicString?]; done)
    | (simp_all [basicString?]; done)
    | (simp [basicString?, *]; done)
    | (rename_i ih
       rw [ih]
       simp only [basicString?, *]
       rw [map_consText]
       done)
    | (rename_i ih
       rw [ih]
       simp only [basicString?, *, ite_true]
       rw [map_consText]
       done)

theorem literalLoop_eq (s acc : List Char) :
    literalLoop s acc = (literalString? s).map fun p => (acc.reverse ++ p.1, p.2) := by
  fun_induction literalLoop s acc with
  | case1 r acc => simp [literalString?]
  | case2 c r acc hc hl ih =>
    rw [ih, literalString?.eq_2 _ _ hc, ite_eq_left hl, map_consText]
  | case3 c r acc hc hl =>
    rw [literalString?.eq_2 _ _ hc, ite_eq_right hl]
    rfl
  | case4 => rfl

theorem mlBasicLoop_eq (s acc : List Char) :
    mlBasicLoop s acc = (mlBasicBody? s).map fun p => (acc.reverse ++ p.1, p.2) := by
  fun_induction mlBasicLoop s acc with
  | case1 acc r => rw [mlBasicBody?.eq_1]; rfl
  | case2 acc r h => rw [mlBasicBody?.eq_2 r h]; rfl
  | case3 acc r h1 h2 => rw [mlBasicBody?.eq_3 r h1 h2]; simp
  | case4 acc a b r c hc ih => rw [ih, mlBasicBody?.eq_4, hc, map_consText]
  | case5 acc a b r hc => rw [mlBasicBody?.eq_4, hc]; rfl
  | case6 acc a b c d r x hc ih => rw [ih, mlBasicBody?.eq_5, hc, map_consText]
  | case7 acc a b c d r hc => rw [mlBasicBody?.eq_5, hc]; rfl
  | case8 acc a b c d e f g h r x hc ih => rw [ih, mlBasicBody?.eq_6, hc, map_consText]
  | case9 acc a b c d e f g h r hc => rw [mlBasicBody?.eq_6, hc]; rfl
  | case10 acc e r h1 h2 h3 c hc ih => rw [ih, mlBasicBody?.eq_7 e r h1 h2 h3]; simp only [hc]; rw [map_consText]
  | case11 acc e r h1 h2 h3 hc t ht ih =>
    rw [ih, mlBasicBody?.eq_7 e r h1 h2 h3]
    simp only [hc]
    split
    · rename_i t' ht'
      rw [ht] at ht'
      cases ht'
      rfl
    · rename_i ht'
      rw [ht] at ht'
      cases ht'
  | case12 acc e r h1 h2 h3 hc ht =>
    rw [mlBasicBody?.eq_7 e r h1 h2 h3]
    simp only [hc]
    split
    · rename_i t' ht'
      rw [ht] at ht'
      cases ht'
    · rfl
  | case13 acc r ih => rw [ih, mlBasicBody?.eq_8, map_consText]
  | case14 acc r ih => rw [ih, mlBasicBody?.eq_9, map_consText]
  | case15 acc c r h1 h2 h3 h4 h5 h6 h7 h8 h9 hc ih =>
    rw [ih, mlBasicBody?.eq_10 c r h1 h2 h3 h4 h5 h6 h7 h8 h9, ite_eq_left hc, map_consText]
  | case16 acc c r h1 h2 h3 h4 h5 h6 h7 h8 h9 hc =>
    rw [mlBasicBody?.eq_10 c r h1 h2 h3 h4 h5 h6 h7 h8 h9, ite_eq_right hc]
    rfl
  | case17 acc => rw [mlBasicBody?.eq_11]; rfl

theorem mlLiteralLoop_eq (s acc : List Char) :
    mlLiteralLoop s acc = (mlLiteralBody? s).map fun p => (acc.reverse ++ p.1, p.2) := by
  fun_induction mlLiteralLoop s acc with
  | case1 r acc => rw [mlLiteralBody?.eq_1]; rfl
  | case2 r acc h => rw [mlLiteralBody?.eq_2 r h]; rfl
  | case3 r acc h1 h2 => rw [mlLiteralBody?.eq_3 r h1 h2]; simp
  | case4 r acc ih => rw [ih, mlLiteralBody?.eq_4, map_consText]
  | case5 r acc ih => rw [ih, mlLiteralBody?.eq_5, map_consText]
  | case6 c r acc h1 h2 h3 h4 h5 hc ih =>
    rw [ih, mlLiteralBody?.eq_6 c r h1 h2 h3 h4 h5, ite_eq_left hc, map_consText]
  | case7 c r acc h1 h2 h3 h4 h5 hc =>
    rw [mlLiteralBody?.eq_6 c r h1 h2 h3 h4 h5, ite_eq_right hc]
    rfl
  | case8 acc => rw [mlLiteralBody?.eq_7]; rfl

theorem map_nil_append (o : Option (List Char × List Char)) :
    o.map (fun p => ([].reverse ++ p.1, p.2)) = o := by
  cases o <;> rfl

theorem stringF?_eq (s : List Char) : stringF? s = string? s := by
  unfold stringF? string?
  split <;> simp only [basicLoop_eq, literalLoop_eq, mlBasicLoop_eq, mlLiteralLoop_eq, map_nil_append]

theorem simpleKeyF?_eq (s : List Char) : simpleKeyF? s = simpleKey? s := by
  unfold simpleKeyF? simpleKey?
  split <;> simp only [basicLoop_eq, literalLoop_eq, map_nil_append]

theorem digitsLoop_eq (ok : Char → Bool) (s acc : List Char) :
    digitsLoop ok s acc = (acc.reverse ++ (moreDigits ok s).1, (moreDigits ok s).2) := by
  fun_induction digitsLoop ok s acc with
  | case1 c r acc hc ih => rw [ih, moreDigits, ite_eq_left hc]; simp
  | case2 c r acc hc => rw [moreDigits, ite_eq_right hc]; simp
  | case3 c r acc hu hc ih =>
    rw [ih, moreDigits.eq_2 _ _ _ hu, ite_eq_left hc]
    simp
  | case4 c r acc hu hc =>
    rw [moreDigits.eq_2 _ _ _ hu, ite_eq_right hc]
    simp
  | case5 acc => simp [moreDigits]

theorem digitsF?_eq (ok : Char → Bool) (s : List Char) : digitsF? ok s = digits? ok s := by
  cases s with
  | nil => rfl
  | cons c r =>
    simp only [digitsF?, digits?, digitsLoop_eq]
    simp

theorem baseValue_append (base : Nat) (l₁ l₂ : List Char) :
    baseValue base (l₁ ++ l₂) = baseValue base l₁ * base ^ l₂.length + baseValue base l₂ := by
  have key : ∀ (l : List Char) (x : Nat),
      l.foldl (fun n c => n * base + (Rfc8259.hexValue? c).getD 0) x = x * base ^ l.length + baseValue base l := by
    intro l
    induction l with
    | nil => intro x; simp [baseValue]
    | cons c cs ih =>
      intro x
      simp only [baseValue, List.foldl_cons] at ih ⊢
      rw [ih, ih (0 * base + _)]
      simp only [List.length_cons, Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul]
      rw [Nat.mul_assoc, Nat.mul_comm base, Nat.add_assoc]
  rw [baseValue, List.foldl_append]
  exact key l₂ _

private theorem baseValueF_eq' (base : Nat) :
    ∀ (n : Nat) (ds : List Char), ds.length = n → baseValueF base ds = baseValue base ds := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ds hn
    rw [baseValueF]
    split
    · rfl
    · rename_i h
      dsimp only
      rw [ih _ (by simp only [List.length_take]; omega) _ rfl, ih _ (by simp only [List.length_drop]; omega) _ rfl]
      conv => rhs; rw [← List.take_append_drop (ds.length - ds.length / 2) ds]
      rw [baseValue_append, List.length_drop, show ds.length - (ds.length - ds.length / 2) = ds.length / 2 by omega]

theorem baseValueF_eq (base : Nat) (ds : List Char) : baseValueF base ds = baseValue base ds :=
  baseValueF_eq' base _ ds rfl

theorem prefixedF?_eq (s : List Char) : prefixedF? s = prefixed? s := by
  unfold prefixedF? prefixed?
  split <;> simp only [digitsF?_eq, baseValueF_eq]

theorem unsignedDecF?_eq (s : List Char) : unsignedDecF? s = unsignedDec? s := by
  unfold unsignedDecF? unsignedDec?
  split
  · rfl
  · simp only [digitsLoop_eq]
    simp
  · rfl

theorem decimalF?_eq (s : List Char) : decimalF? s = decimal? s := by
  unfold decimalF? decimal?
  simp only [unsignedDecF?_eq, digitsF?_eq]
  rfl

theorem scalarF?_eq (s : List Char) : scalarF? s = scalar? s := by
  unfold scalarF? scalar?
  simp only [stringF?_eq, prefixedF?_eq, decimalF?_eq]
  rfl

/-! ### What the functions leave is no longer than what they read -/

theorem basicLoop_length {s acc t r : List Char} (h : basicLoop s acc = some (t, r)) : r.length < s.length := by
  fun_induction basicLoop s acc generalizing t r
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (cases h)
    | (rename_i ih; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc ih; rw [ite_eq_left hc] at h; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc; rw [ite_eq_right hc] at h; cases h)

theorem literalLoop_length {s acc t r : List Char} (h : literalLoop s acc = some (t, r)) : r.length < s.length := by
  fun_induction literalLoop s acc generalizing t r
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (cases h)
    | (rename_i ih; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc ih; rw [ite_eq_left hc] at h; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc; rw [ite_eq_right hc] at h; cases h)

theorem mlBasicLoop_length {s acc t r : List Char} (h : mlBasicLoop s acc = some (t, r)) : r.length < s.length := by
  fun_induction mlBasicLoop s acc generalizing t r
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (cases h)
    | (rename_i e r' x1 x2 x3 x4 t' hn ih
       have := ih h
       have := newline?_length hn
       have := ws_length (e :: r')
       have := wsNewlines_length t'
       simp only [List.length_cons] at *
       omega)
    | (rename_i ih; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc ih; rw [ite_eq_left hc] at h; have := ih h; simp only [List.length_cons] at *; omega)
    | (rename_i hc; rw [ite_eq_right hc] at h; cases h)

theorem mlLiteralLoop_length {s acc t r : List Char} (h : mlLiteralLoop s acc = some (t, r)) :
    r.length < s.length := by
  fun_induction mlLiteralLoop s acc generalizing t r
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega)
    | (cases h)
    | (rename_i ih; have := ih h; simp only [List.length_cons] at *; omega)

theorem newline?_getD_length (r : List Char) : ((newline? r).getD r).length ≤ r.length := by
  cases h : newline? r with
  | none => simp
  | some t => have := newline?_length h; simp; omega

theorem stringF?_length {s t r : List Char} (h : stringF? s = some (t, r)) : r.length < s.length := by
  unfold stringF? at h
  split at h
  · have := mlBasicLoop_length h
    have := newline?_getD_length ‹_›
    simp only [List.length_cons]
    omega
  · have := basicLoop_length h
    simp only [List.length_cons]
    omega
  · have := mlLiteralLoop_length h
    have := newline?_getD_length ‹_›
    simp only [List.length_cons]
    omega
  · have := literalLoop_length h
    simp only [List.length_cons]
    omega
  · cases h

theorem simpleKeyF?_length {s r : List Char} {k : String} (h : simpleKeyF? s = some (k, r)) : r.length < s.length := by
  unfold simpleKeyF? at h
  split at h
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := basicLoop_length hp
    simp only [List.length_cons]
    omega
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have := literalLoop_length hp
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

theorem digitsLoop_length (ok : Char → Bool) (s acc : List Char) : (digitsLoop ok s acc).2.length ≤ s.length := by
  fun_induction digitsLoop ok s acc
  all_goals first
    | (rename_i ih; simp only [List.length_cons] at *; omega)
    | (simp; done)

theorem digitsF?_length {ok : Char → Bool} {s ds r : List Char} (h : digitsF? ok s = some (ds, r)) :
    r.length < s.length := by
  unfold digitsF? at h
  split at h
  · split at h
    · rename_i c s' hc
      simp only [Option.some.injEq] at h
      have := digitsLoop_length ok s' [c]
      rw [h] at this
      dsimp only at this
      simp only [List.length_cons]
      omega
    · cases h
  · cases h

theorem prefixedF?_length {s r : List Char} {v : Value} (h : prefixedF? s = some (v, r)) : r.length < s.length := by
  unfold prefixedF? at h
  split at h <;>
    first
    | cases h
    | (obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at he
       obtain ⟨-, rfl⟩ := he
       have := digitsF?_length hp
       simp only [List.length_cons]
       omega)

theorem sign_length (s : List Char) : (sign s).2.length ≤ s.length := by
  unfold sign
  split <;> simp

theorem unsignedDecF?_length {s ds r : List Char} (h : unsignedDecF? s = some (ds, r)) : r.length < s.length := by
  unfold unsignedDecF? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · split at h
    · rename_i c s' _ hc
      simp only [Option.some.injEq] at h
      have := digitsLoop_length Char.isDigit s' [c]
      rw [h] at this
      dsimp only at this
      simp only [List.length_cons]
      omega
    · cases h
  · cases h

theorem decimalF?_length {s r : List Char} {v : Value} (h : decimalF? s = some (v, r)) : r.length ≤ s.length := by
  unfold decimalF? at h
  have l0 := sign_length s
  cases h1 : unsignedDecF? (sign s).2 with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨whole, r1⟩ := p
    have l1 := unsignedDecF?_length h1
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i t
      cases h2 : digitsF? Char.isDigit t with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨fr, r2⟩ := q
        have l2 := digitsF?_length h2
        simp only [h2, Option.map_some, Option.bind_some] at h
        split at h
        · rename_i e t2
          split at h
          · cases h3 : digitsF? Char.isDigit (sign t2).2 with
            | none => simp [h3] at h
            | some q =>
              obtain ⟨ex, r3⟩ := q
              have := digitsF?_length h3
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
        · cases h3 : digitsF? Char.isDigit (sign t2).2 with
          | none => simp [h3] at h
          | some q =>
            obtain ⟨ex, r3⟩ := q
            have := digitsF?_length h3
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

theorem fullDate?_length {s r : List Char} {d : LocalDate} (h : fullDate? s = some (d, r)) : r.length < s.length := by
  unfold fullDate? at h
  repeat' split at h
  all_goals (cases h; try (simp only [List.length_cons] <;> omega))

theorem dropWhile_length_le (p : Char → Bool) (l : List Char) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix (l := l) p).length_le

theorem seconds_length (s : List Char) : (seconds s).2.2.length ≤ s.length := by
  unfold seconds
  repeat' split
  all_goals first
    | (simp only [List.length_cons] <;> omega)
    | (rename_i t _ _
       have := dropWhile_length_le Char.isDigit t
       simp only [List.length_cons]
       omega)
    | (simp; done)

theorem partialTime?_length {s r : List Char} {t : LocalTime} (h : partialTime? s = some (t, r)) :
    r.length < s.length := by
  unfold partialTime? at h
  split at h
  · rename_i r'
    have := seconds_length r'
    repeat' split at h
    all_goals (cases h; try (simp only [List.length_cons] at * <;> omega))
  · cases h

theorem timeOffset?_length {s r : List Char} {o : Int} (h : timeOffset? s = some (o, r)) : r.length < s.length := by
  unfold timeOffset? at h
  repeat' split at h
  all_goals (cases h; try (simp only [List.length_cons] <;> omega))

theorem dateTime?_length {s r : List Char} {d : DateTime} (h : dateTime? s = some (d, r)) : r.length < s.length := by
  unfold dateTime? at h
  split at h
  · rename_i d' c r' hd
    have l1 := fullDate?_length hd
    split at h
    · rename_i t u ht
      have l2 : u.length < r'.length := by
        split at ht
        · exact partialTime?_length ht
        · cases ht
      split at h
      · rename_i o w ho
        have := timeOffset?_length ho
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
    have := fullDate?_length hd
    exact this
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact partialTime?_length hp

theorem scalarF?_length {s r : List Char} {v : Value} (h : scalarF? s = some (v, r)) : r.length ≤ s.length := by
  unfold scalarF? at h
  split at h
  · rename_i t r' hs
    cases h
    exact Nat.le_of_lt (stringF?_length hs)
  · cases h
    simp only [List.length_cons] <;> omega
  · cases h
    simp only [List.length_cons] <;> omega
  · split at h
    · rename_i d r' hd
      cases h
      exact Nat.le_of_lt (dateTime?_length hd)
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact Nat.le_of_lt (prefixedF?_length h)
      · exact decimalF?_length h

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

end ExactJSON.TOML

end
