module

public import ExactJSON.Rfc8259

/-!
The value of digits read one at a time, as the readers read a number's digits: a `DigitAcc` holds them in chunks, in a
list, so that pushing a digit takes constant time even where the accumulator is shared, as it is in the state of a
reader that is kept while the reader steps; and `value` combines the chunks at powers of the base that it computes once
each, by squaring, in time about linear in the number of digits and in memory about that of the value. Pushing digits
computes what folding `n * b + d` over them computes (`value_foldl`), and so what `Rfc8259.digitsValue` gives decimal
digits (`value_digits`) and `Rfc8259.numberOf` a number (`numberOf_acc`).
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

/-- Each `(m, p)` of `ps` is the power of `b` that `m` chunks shift by, and that `m`: `p = b ^ (chunkSize * m)`. -/
def ChunkPowers (b : Nat) (ps : List (Nat × Nat)) : Prop := ∀ x ∈ ps, x.2 = b ^ (chunkSize * x.1)

/-- The powers that `value` shifts chunks by, each with the number of chunks it shifts by: `(m, p)`, then the square
of `p` and twice `m`, as long as twice `m` is below `L`, the greatest first, before `ps`. -/
def chunkPowers (L m p : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  if _h : 0 < m ∧ 2 * m < L then chunkPowers L (2 * m) (p * p) ((m, p) :: ps) else (m, p) :: ps
termination_by L - m

/-- The value of the chunks of `cs` from `i` to `j`, of `chunkSize` digits in base `b` each: for the first `(m, p)` of
`ps` with `m` below `j - i`, that of the chunks before the last `m`, times `p`, plus that of the last `m`, each
combined so in turn by the powers after it; as `ofChunks` folds them if no power is left. -/
def chunksValue (b : Nat) (cs : Array Nat) : List (Nat × Nat) → Nat → Nat → Nat
  | ps, i, j =>
    if i + 1 < j then
      match ps with
      | [] => ofChunks b ((cs.toList.drop i).take (j - i))
      | (m, p) :: rest =>
        if m < j - i then chunksValue b cs rest i (j - m) * p + chunksValue b cs rest (j - m) j
        else chunksValue b cs rest i j
    else if h' : i < j ∧ i < cs.size then cs[i]'h'.2 else 0

/-- The index of the first of the chunks of `cs` from `i` on that is not 0, or of their end if none is. -/
def firstNonzero (cs : Array Nat) (i : Nat) : Nat :=
  if h : i < cs.size then if cs[i] = 0 then firstNonzero cs (i + 1) else i else i
termination_by cs.size - i

/-- The value of the digits of `a` in base `b`: `cur` itself when there are fewer than `chunkSize`; else that of its
chunks from the first that is not 0, combined at powers of `b` that are each computed once, from the square of the one
before. -/
def value (b : Nat) (a : DigitAcc) : Nat :=
  match a.chunks with
  | [] => a.cur
  | _ =>
    let cs := a.chunks.toArray.reverse
    let i := firstNonzero cs 0
    chunksValue b cs (chunkPowers (cs.size - i) 1 (b ^ chunkSize) []) i cs.size * b ^ a.len + a.cur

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

theorem chunkPowers_powers (b L m p : Nat) (ps : List (Nat × Nat)) (hp : p = b ^ (chunkSize * m))
    (hps : ChunkPowers b ps) : ChunkPowers b (chunkPowers L m p ps) := by
  fun_induction chunkPowers L m p ps with
  | case1 m p ps h ih =>
    refine ih (by rw [hp, ← Nat.pow_add, ← Nat.mul_add, ← Nat.two_mul]) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hps x hx
  | case2 m p ps h =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hps x hx

theorem chunksValue_eq (b : Nat) (cs : Array Nat) (ps : List (Nat × Nat)) (i j : Nat) (hps : ChunkPowers b ps)
    (hij : i ≤ j) (hj : j ≤ cs.size) :
    chunksValue b cs ps i j = ofChunks b ((cs.toList.drop i).take (j - i)) := by
  fun_induction chunksValue b cs ps i j with
  | case1 i j h => rfl
  | case2 i j h m p rest hm ih₁ ih₂ =>
    have hp : p = b ^ (chunkSize * m) := hps (m, p) List.mem_cons_self
    have hrest : ChunkPowers b rest := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    rw [ih₁ hrest (by omega) (by omega), ih₂ hrest (by omega) hj, hp,
      show j - i = (j - m - i) + m by omega, List.take_add, List.drop_drop,
      show i + (j - m - i) = j - m by omega, show j - (j - m) = m by omega, ofChunks_append, List.length_take,
      List.length_drop, Array.length_toList, Nat.min_eq_left (by omega)]
  | case3 i j h m p rest hm ih =>
    exact ih (fun x hx => hps x (List.mem_cons_of_mem _ hx)) hij hj
  | case4 ps i j h h' =>
    rw [List.drop_eq_getElem_cons (by simpa using h'.2), show j - i = 0 + 1 by omega, List.take_succ_cons,
      List.take_zero]
    simp [ofChunks]
  | case5 ps i j h h' =>
    rw [show j - i = 0 by omega, List.take_zero]
    rfl

theorem firstNonzero_le (cs : Array Nat) (i : Nat) (hi : i ≤ cs.size) : firstNonzero cs i ≤ cs.size := by
  fun_induction firstNonzero cs i with
  | case1 i h h0 ih => exact ih (by omega)
  | case2 i h h0 => omega
  | case3 i h => exact hi

theorem ofChunks_zero_cons (b : Nat) (l : List Nat) : ofChunks b (0 :: l) = ofChunks b l := by
  simp only [ofChunks, List.foldl_cons, Nat.zero_mul, Nat.add_zero]

theorem ofChunks_drop_firstNonzero (b : Nat) (cs : Array Nat) (i : Nat) :
    ofChunks b (cs.toList.drop (firstNonzero cs i)) = ofChunks b (cs.toList.drop i) := by
  fun_induction firstNonzero cs i with
  | case1 i h h0 ih =>
    rw [ih, List.drop_eq_getElem_cons (show i < cs.toList.length by simpa using h)]
    simp only [Array.getElem_toList, h0, ofChunks_zero_cons]
  | case2 => rfl
  | case3 => rfl

theorem value_eq (b : Nat) (a : DigitAcc) : a.value b = ofChunks b a.chunks.reverse * b ^ a.len + a.cur := by
  unfold value
  split
  · rename_i h
    simp [h, ofChunks]
  · dsimp only
    rw [chunksValue_eq b _ _ _ _ (chunkPowers_powers b _ 1 _ [] (by rw [Nat.mul_one]) (fun _ h => absurd h
      List.not_mem_nil)) (firstNonzero_le _ 0 (Nat.zero_le _)) (Nat.le_refl _),
      List.take_of_length_le (by simp), ofChunks_drop_firstNonzero, List.drop_zero, Array.toList_reverse]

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
