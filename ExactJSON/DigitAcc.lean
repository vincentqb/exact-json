module

public import ExactJSON.Rfc8259

/-!
The value of digits read one at a time, as the readers read a number's digits: a `DigitAcc` holds them in chunks, in a
list, so that pushing a digit takes constant time even where the accumulator is shared, as it is in the state of a
reader that is kept while the reader steps; and `value` combines the chunks by halves, in time about linear in the
number of digits and in memory about that of the value. Pushing digits computes what folding `n * b + d` over them
computes (`value_foldl`), and so what `Rfc8259.digitsValue` gives decimal digits (`value_digits`) and `Rfc8259.numberOf`
a number (`numberOf_acc`).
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

/-- The value of the chunks of `cs` from `i` to `j`, of `chunkSize` digits in base `b` each, by halves. -/
def chunksValue (b : Nat) (cs : Array Nat) (i j : Nat) : Nat :=
  if _h : i + 1 < j then
    chunksValue b cs i ((i + j) / 2) * b ^ (chunkSize * (j - (i + j) / 2)) + chunksValue b cs ((i + j) / 2) j
  else if h' : i < j ∧ i < cs.size then cs[i]'h'.2 else 0
termination_by j - i

/-- The value of the digits of `a` in base `b`: `cur` itself when there are fewer than `chunkSize`. -/
def value (b : Nat) (a : DigitAcc) : Nat :=
  match a.chunks with
  | [] => a.cur
  | _ =>
    let cs := a.chunks.toArray.reverse
    chunksValue b cs 0 cs.size * b ^ a.len + a.cur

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

/-- The value of chunks of `chunkSize` digits in base `b` each, one after another. -/
def ofChunks (b : Nat) (l : List Nat) : Nat := l.foldl (fun n x => n * b ^ chunkSize + x) 0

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

theorem chunksValue_eq (b : Nat) (cs : Array Nat) (i j : Nat) (hij : i ≤ j) (hj : j ≤ cs.size) :
    chunksValue b cs i j = ofChunks b ((cs.toList.drop i).take (j - i)) := by
  fun_induction chunksValue b cs i j with
  | case1 i j h ih₁ ih₂ =>
    rw [ih₁ (by omega) (by omega), ih₂ (by omega) (by omega),
      show j - i = ((i + j) / 2 - i) + (j - (i + j) / 2) by omega, List.take_add, List.drop_drop,
      show i + ((i + j) / 2 - i) = (i + j) / 2 by omega, ofChunks_append, List.length_take, List.length_drop,
      Array.length_toList, Nat.min_eq_left (by omega)]
  | case2 i j h h' =>
    rw [List.drop_eq_getElem_cons (by simpa using h'.2), show j - i = 0 + 1 by omega, List.take_succ_cons,
      List.take_zero]
    simp [ofChunks]
  | case3 i j h h' =>
    rw [show j - i = 0 by omega, List.take_zero]
    rfl

theorem value_eq (b : Nat) (a : DigitAcc) : a.value b = ofChunks b a.chunks.reverse * b ^ a.len + a.cur := by
  unfold value
  split
  · rename_i h
    simp [h, ofChunks]
  · dsimp only
    rw [chunksValue_eq b _ 0 _ (Nat.zero_le _) (Nat.le_refl _), List.drop_zero, Nat.sub_zero,
      ← Array.length_toList, List.take_length, Array.toList_reverse]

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
