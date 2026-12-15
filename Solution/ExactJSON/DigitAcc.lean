module

public import ExactJSON.Rfc8259

/-!
The value of digits read one at a time, as the readers read a number's digits: a `DigitAcc` holds them in chunks, in a
list, so that pushing a digit takes constant time whether or not the accumulator is shared, with no reader relying on
holding it alone; and `value` combines the chunks two at a time, at powers of the base that it computes once each, by
squaring, in time about linear in the number of digits and in memory about that of the value. Pushing digits computes
what folding `n * b + d` over them computes (`value_foldl`), and so what `Rfc8259.digitsValue` gives decimal digits
(`value_digits`) and `Rfc8259.numberOf` a number (`numberOf_acc`).
-/

@[expose] public section

namespace ExactJSON

/-- How many digits a chunk of a `DigitAcc` holds: few enough that a chunk in base 16 or less fits in 60 bits. -/
def chunkSize : Nat := 15

/-- Digits read in some base: `chunks`, each the value of `chunkSize` digits, the last first, then `cur`, the value of
the `len` digits after them, fewer than `chunkSize`. -/
structure DigitAcc where
  chunks : List Nat
  cur : Nat
  len : Nat
  len_lt : len < chunkSize

namespace DigitAcc

/-- No digits. -/
def empty : DigitAcc := ⟨[], 0, 0, by decide⟩

/-- The digit `d` in base `b` after those of `a`. -/
@[inline] def push (b : Nat) (a : DigitAcc) (d : Nat) : DigitAcc :=
  if h : a.len + 1 < chunkSize then ⟨a.chunks, a.cur * b + d, a.len + 1, h⟩
  else ⟨(a.cur * b + d) :: a.chunks, 0, 0, by decide⟩

/-- The value of chunks of `chunkSize` digits in base `b` each, one after another. -/
def ofChunks (b : Nat) (l : List Nat) : Nat := l.foldl (fun n x => n * b ^ chunkSize + x) 0

/-- The values of `cs` from `i` on, two at a time, after those of `acc`: the first of two plus the second times `p`,
and the last alone when no second follows it. -/
private def pairs (p : Nat) (cs : Array Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i + 1 < cs.size then pairs p cs (i + 2) (acc.push (cs[i] + cs[i + 1] * p))
  else if h : i < cs.size then acc.push cs[i] else acc
termination_by cs.size - i

private theorem size_pairs (p : Nat) (cs : Array Nat) (i : Nat) (acc : Array Nat) :
    (pairs p cs i acc).size = acc.size + (cs.size - i + 1) / 2 := by
  fun_induction pairs p cs i acc with
  | case1 i acc h ih => rw [ih, Array.size_push]; omega
  | case2 i acc h h' => rw [Array.size_push]; omega
  | case3 i acc h h' => omega

/-- The value of `cs`, the lowest first, each worth `p` times the one before it: while more than two are left, that of
their pairs at the square of `p`, so that each power is computed once, from the square of the one before, by `^ 2`
past 64 bits, as it squares a large number in less time than `*` multiplies it by itself; else the first plus the
second, if any, times `p`. -/
private def combine (p : Nat) (cs : Array Nat) : Nat :=
  if _h : 2 < cs.size then combine (if p < 2 ^ 64 then p * p else p ^ 2) (pairs p cs 0 #[])
  else if h : 1 < cs.size then cs[0] + cs[1] * p
  else if h : 0 < cs.size then cs[0] else 0
termination_by cs.size
decreasing_by simp only [size_pairs, List.size_toArray, List.length_nil]; omega

/-- `cs` without the zeros at its end. -/
private def dropZeros (cs : Array Nat) : Array Nat :=
  if h : 0 < cs.size then (if cs[cs.size - 1] = 0 then dropZeros cs.pop else cs) else cs
termination_by cs.size
decreasing_by simp only [Array.size_pop]; omega

/-- The value of the digits of `a` in base `b`: `cur` itself when there are fewer than `chunkSize`; else that of its
chunks from the first that is not 0, combined two at a time from the last, at powers of `b` that are each computed
once, from the square of the one before. -/
@[no_expose] def value (b : Nat) (a : DigitAcc) : Nat :=
  match a.chunks with
  | [] => a.cur
  | cs => combine (b ^ chunkSize) (dropZeros cs.toArray) * b ^ a.len + a.cur

/-- The number of digits of `a`. -/
def count (a : DigitAcc) : Nat := chunkSize * a.chunks.length + a.len

/-- The value of the decimal digit `c`, as `Nat.ofDigitChars` takes it. -/
@[inline] def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- The value of the digit `c` in base 16 or less, as `Rfc8259.hexValue?` gives it; 0 for a character that is not
one. -/
@[inline] def hexValue (c : Char) : Nat := (Rfc8259.hexValue? c).getD 0

/-- The decimal digits `ds`. -/
def ofDigits (ds : List Char) : DigitAcc := ds.foldl (fun a c => a.push 10 (digitValue c)) empty

/-! ### The value of the digits pushed -/

theorem foldl_chunks (b : Nat) (l : List Nat) (x : Nat) :
    l.foldl (fun n y => n * b ^ chunkSize + y) x = x * b ^ (chunkSize * l.length) + ofChunks b l := by
  induction l generalizing x with
  | nil => simp [ofChunks]
  | cons y ys ih =>
    simp only [List.foldl_cons, ofChunks, Nat.zero_mul, Nat.zero_add] at ih ⊢
    rw [ih, ih y, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc,
      Nat.mul_comm (b ^ chunkSize)]

theorem ofChunks_append (b : Nat) (l₁ l₂ : List Nat) :
    ofChunks b (l₁ ++ l₂) = ofChunks b l₁ * b ^ (chunkSize * l₂.length) + ofChunks b l₂ := by
  rw [ofChunks, List.foldl_append, foldl_chunks]
  rfl

theorem ofChunks_zero_cons (b : Nat) (l : List Nat) : ofChunks b (0 :: l) = ofChunks b l := by
  simp only [ofChunks, List.foldl_cons, Nat.zero_mul, Nat.add_zero]

/-- The value of `l`, the lowest first, each worth `p` times the one before it. -/
private def lowFirst (p : Nat) (l : List Nat) : Nat := l.foldr (fun x n => n * p + x) 0

private theorem lowFirst_eq (b : Nat) (l : List Nat) : lowFirst (b ^ chunkSize) l = ofChunks b l.reverse := by
  rw [lowFirst, ofChunks, List.foldl_reverse]

private theorem lowFirst_dropZeros (p : Nat) (cs : Array Nat) :
    lowFirst p (dropZeros cs).toList = lowFirst p cs.toList := by
  fun_induction dropZeros cs with
  | case1 cs h h0 ih =>
    rw [ih]
    obtain ⟨ys, a, rfl⟩ := Array.exists_push_of_size_pos h
    simp at h0
    simp [lowFirst, h0]
  | case2 => rfl
  | case3 => rfl

/-- The values of `l` two at a time, as `pairs` gives those of an array. -/
private def pairList (p : Nat) : List Nat → List Nat
  | x :: y :: rest => (x + y * p) :: pairList p rest
  | l => l

private theorem lowFirst_pairList (p : Nat) : ∀ l : List Nat, lowFirst (p * p) (pairList p l) = lowFirst p l
  | x :: y :: rest => by
    have ih := lowFirst_pairList p rest
    simp only [lowFirst, pairList, List.foldr_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.mul_assoc]
    omega
  | [] => rfl
  | [x] => by simp [lowFirst, pairList]

private theorem pairs_toList (p : Nat) (cs : Array Nat) (i : Nat) (acc : Array Nat) :
    (pairs p cs i acc).toList = acc.toList ++ pairList p (cs.toList.drop i) := by
  fun_induction pairs p cs i acc with
  | case1 i acc h ih =>
    rw [ih, List.drop_eq_getElem_cons (show i < cs.toList.length by simp; omega),
      List.drop_eq_getElem_cons (show i + 1 < cs.toList.length by simpa using h)]
    simp [pairList]
  | case2 i acc h h' =>
    rw [List.drop_eq_getElem_cons (show i < cs.toList.length by simpa using h'),
      List.drop_eq_nil_of_le (show cs.toList.length ≤ i + 1 by simp; omega)]
    simp [pairList]
  | case3 i acc h h' =>
    rw [List.drop_eq_nil_of_le (show cs.toList.length ≤ i by simp; omega)]
    simp [pairList]

private theorem combine_eq (p : Nat) (cs : Array Nat) : combine p cs = lowFirst p cs.toList := by
  fun_induction combine p cs with
  | case1 p cs h ih =>
    simp only [Nat.pow_two, dite_eq_ite, ite_self] at ih ⊢
    rw [ih, pairs_toList]
    simp [lowFirst_pairList]
  | case2 p cs h h' =>
    obtain ⟨l⟩ := cs
    have hl : l.length = 2 := by have : (Array.mk l).size = l.length := rfl; omega
    match l, hl with
    | [x, y], _ => simp [lowFirst]; omega
  | case3 p cs h h' h'' =>
    obtain ⟨l⟩ := cs
    have hl : l.length = 1 := by have : (Array.mk l).size = l.length := rfl; omega
    match l, hl with
    | [x], _ => simp [lowFirst]
  | case4 p cs h h' h'' =>
    obtain ⟨l⟩ := cs
    have hl : l.length = 0 := by have : (Array.mk l).size = l.length := rfl; omega
    match l, hl with
    | [], _ => rfl

theorem value_eq (b : Nat) (a : DigitAcc) : a.value b = ofChunks b a.chunks.reverse * b ^ a.len + a.cur := by
  unfold value
  split
  · rename_i h
    simp [h, ofChunks]
  · rw [combine_eq, lowFirst_dropZeros, List.toList_toArray, lowFirst_eq]

theorem value_empty (b : Nat) : empty.value b = 0 := by
  simp [value_eq, empty, ofChunks]

theorem value_push (b : Nat) (a : DigitAcc) (d : Nat) : (a.push b d).value b = a.value b * b + d := by
  unfold push
  split
  · rename_i h
    simp only [value_eq, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  · rename_i h
    have hl : a.len + 1 = chunkSize := by have := a.len_lt; omega
    simp only [value_eq, List.reverse_cons, ofChunks_append, List.length_singleton, Nat.mul_one, Nat.pow_zero,
      Nat.add_zero]
    rw [← hl, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    simp [ofChunks]

/-- Pushing the digits that `f` gives the elements of `l`, in base `b`, computes what folding `n * b + d` over them
computes. -/
theorem value_foldl {α : Type} (b : Nat) (f : α → Nat) (l : List α) (a : DigitAcc) :
    (l.foldl (fun a x => a.push b (f x)) a).value b = l.foldl (fun n x => n * b + f x) (a.value b) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, value_push]

theorem value_ofDigitChars (ds : List Char) (a : DigitAcc) :
    (ds.foldl (fun a c => a.push 10 (digitValue c)) a).value 10 = Nat.ofDigitChars 10 ds (a.value 10) := by
  rw [value_foldl, Nat.ofDigitChars_eq_foldl]
  congr
  funext n c
  rw [Nat.mul_comm]
  rfl

/-- Decimal digits pushed are worth what `Rfc8259.digitsValue` gives them. -/
theorem value_digits (ds : List Char) : (ofDigits ds).value 10 = Rfc8259.digitsValue ds := by
  rw [ofDigits, value_ofDigitChars, value_empty, Rfc8259.digitsValue_eq]

theorem ofDigits_append (l₁ l₂ : List Char) :
    ofDigits (l₁ ++ l₂) = l₂.foldl (fun a c => a.push 10 (digitValue c)) (ofDigits l₁) := by
  rw [ofDigits, List.foldl_append]
  rfl

/-! ### The number of digits pushed -/

theorem count_push (b : Nat) (a : DigitAcc) (d : Nat) : (a.push b d).count = a.count + 1 := by
  unfold push
  split
  · rfl
  · have := a.len_lt
    simp only [count, List.length_cons, Nat.mul_succ]
    omega

theorem count_foldl {α : Type} (b : Nat) (f : α → Nat) (l : List α) (a : DigitAcc) :
    (l.foldl (fun a x => a.push b (f x)) a).count = a.count + l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, count_push, List.length_cons]; omega

theorem count_empty : empty.count = 0 := rfl

theorem count_ofDigits (ds : List Char) : (ofDigits ds).count = ds.length := by
  rw [ofDigits, count_foldl, count_empty, Nat.zero_add]

end DigitAcc

/-! ### Numbers -/

/-- `Rfc8259.numberOf negative whole fraction exponent`, from the digits of `whole` and then of the fraction, pushed
in `a`, and the number `fraction` of the fraction's digits, if it has one. -/
def numberOfAcc (negative : Bool) (a : DigitAcc) (fraction : Option Nat) (exponent : Option Int) : Value :=
  let m := a.value 10
  let n : Int := if negative then -(m : Int) else m
  match fraction, exponent with
  | none, none => .integer n
  | _, _ => .decimal (Decimal.normalize n (exponent.getD 0 - (fraction.getD 0 : Int)))

theorem numberOf_acc (negative : Bool) (whole : List Char) (fraction : Option (List Char)) (exponent : Option Int) :
    numberOfAcc negative (DigitAcc.ofDigits (whole ++ fraction.getD [])) (fraction.map List.length) exponent =
      Rfc8259.numberOf negative whole fraction exponent := by
  unfold numberOfAcc Rfc8259.numberOf
  rw [DigitAcc.value_digits]
  cases fraction <;> cases exponent <;> rfl

end ExactJSON

end
