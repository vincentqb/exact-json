module

public import ExactJSON.TextLaws

/-!
What reading one JSON text gives, from RFC 8259's grammar: the value the bytes hold, or where and why no JSON text
goes on with them. `reader_run` states that `Value.reader` reads so.
-/

@[expose] public section

namespace ExactJSON

/-- The bytes `p` begin a UTF-8 text: some bytes after them make one. -/
def Utf8Begins (p : ByteArray) : Prop := ∃ rest s, String.fromUTF8? (p ++ rest) = some s

open Classical in
/-- How many of the bytes of `b` a JSON text of a value nested at most `maxDepth` deep may begin with: the bytes up
to the first that no such text goes on with, or all of them. -/
noncomputable def viable (maxDepth : Nat) (b : ByteArray) : Nat := go 0
where
  /-- From `n` bytes that such a text may begin with, one more while such a text may begin with them. -/
  go (n : Nat) : Nat :=
    if h : n < b.size ∧ Begins maxDepth (b.extract 0 (n + 1)) then go (n + 1) else n
  termination_by b.size - n
  decreasing_by exact Nat.sub_lt_sub_left h.1 (Nat.lt_succ_self n)

open Classical in
/-- What reading `b` as one JSON text of a value nested at most `maxDepth` deep gives: the value that `b` holds, if it
holds one within the bound; else an error at the end of the longest prefix of `b` that such a text begins with
(`viable`), which says why: `the text ends early` when that prefix is all of `b`; `not UTF-8` when no UTF-8 text
begins with that prefix and the byte after it; and else that no such JSON text goes on with the character that the
byte after it begins or goes on with. -/
noncomputable def readSpec (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  if h : ∃ v, Holds b v ∧ v.depth ≤ maxDepth then .ok h.choose
  else
    let n := viable maxDepth b
    .error ⟨n, if n = b.size then "the text ends early"
      else if Utf8Begins (b.extract 0 (n + 1)) then "no JSON text within the depth limit goes on with this character"
      else "not UTF-8"⟩

/-- Bytes hold one value at most. -/
theorem Holds.unique {b : ByteArray} {v w : Value} (hv : Holds b v) (hw : Holds b w) : v = w := by
  obtain ⟨s, hs, hv⟩ := hv
  obtain ⟨t, ht, hw⟩ := hw
  rw [hs, Option.some.injEq] at ht
  subst ht
  rw [← Rfc8259.read?_iff_text] at hv hw
  rw [hv, Option.some.injEq] at hw
  exact hw

/-- Reading gives a value exactly when the bytes hold it within the bound. -/
theorem readSpec_ok {maxDepth : Nat} {b : ByteArray} {v : Value} :
    readSpec maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  unfold readSpec
  split
  · next h =>
    rw [Except.ok.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hv
      exact Holds.unique h.choose_spec.1 hv.1
  · next h =>
    constructor
    · intro he
      cases he
    · intro hv
      exact absurd ⟨v, hv⟩ h

/-- A JSON text of a value within the bound begins with each prefix of bytes that one begins with. -/
theorem Begins.extract {maxDepth : Nat} {b : ByteArray} {m n : Nat} (h : Begins maxDepth (b.extract 0 m))
    (hn : n ≤ m) : Begins maxDepth (b.extract 0 n) := by
  obtain ⟨rest, v, hv, hd⟩ := h
  refine ⟨b.extract n m ++ rest, v, ?_, hd⟩
  rw [← ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract n (Nat.zero_le n) hn]
  exact hv

/-- `viable` is the length of the prefix that such a text begins with, and that no such text goes on from by the byte
after it, if there is one. -/
theorem viable_eq {maxDepth : Nat} {b : ByteArray} {n : Nat} (hn : n ≤ b.size) (h : Begins maxDepth (b.extract 0 n))
    (hnext : n < b.size → ¬ Begins maxDepth (b.extract 0 (n + 1))) : viable maxDepth b = n := by
  suffices ∀ d k, n - k = d → k ≤ n → viable.go maxDepth b k = n from this _ 0 rfl (Nat.zero_le n)
  intro d
  induction d with
  | zero =>
    intro k hd hk
    obtain rfl : k = n := by omega
    rw [viable.go, dite_eq_right (fun h' => hnext h'.1 h'.2)]
  | succ d ih =>
    intro k hd hk
    rw [viable.go, dite_eq_left ⟨by omega, h.extract (by omega)⟩]
    exact ih (k + 1) (by omega) (by omega)

/-- A JSON text within any bound, such as `null`, begins with the empty bytes. -/
theorem begins_empty (maxDepth : Nat) : Begins maxDepth .empty := by
  refine ⟨⟨#[110, 117, 108, 108]⟩, .null, ⟨"null", by decide, ?_⟩, by simp [Value.depth]⟩
  exact Rfc8259.text_iff_strict.mpr ⟨[], _, [], rfl, by simp [Rfc8259.Ws], .null, by simp [Rfc8259.Ws]⟩

/-- The prefix of `viable` bytes is one that such a text begins with, and no such text goes on from it by the byte
after it, if there is one. -/
theorem viable_spec (maxDepth : Nat) (b : ByteArray) :
    viable maxDepth b ≤ b.size ∧ Begins maxDepth (b.extract 0 (viable maxDepth b)) ∧
      (viable maxDepth b < b.size → ¬ Begins maxDepth (b.extract 0 (viable maxDepth b + 1))) := by
  suffices ∀ k, k ≤ b.size → Begins maxDepth (b.extract 0 k) →
      viable.go maxDepth b k ≤ b.size ∧ Begins maxDepth (b.extract 0 (viable.go maxDepth b k)) ∧
        (viable.go maxDepth b k < b.size → ¬ Begins maxDepth (b.extract 0 (viable.go maxDepth b k + 1))) from
    this 0 (Nat.zero_le _) (by rw [ByteArray.extract_same]; exact begins_empty maxDepth)
  intro k
  fun_induction viable.go maxDepth b k with
  | case1 k h ih => exact fun _ _ => ih h.1 h.2
  | case2 k h => exact fun hk hb => ⟨hk, hb, fun hlt hb' => h ⟨hlt, hb'⟩⟩

/-- The text `1` holds the integer 1. -/
theorem holds_one : Holds ⟨#[49]⟩ (.integer 1) := by
  refine ⟨"1", by decide, ?_⟩
  refine Rfc8259.text_iff_strict.mpr ⟨[], ['1'], [], rfl, by simp [Rfc8259.Ws], .number ?_, by simp [Rfc8259.Ws]⟩
  refine ⟨false, ['1'], [], [], none, none, rfl, ⟨⟨by simp, by decide⟩, by simp⟩, .none, .none, ?_⟩
  simp [Rfc8259.numberOf, Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]

/-- A JSON text within any bound begins with `1`. -/
theorem begins_one (maxDepth : Nat) : Begins maxDepth ⟨#[49]⟩ :=
  ⟨.empty, .integer 1, by simpa using holds_one, by simp [Value.depth]⟩

/-- The text `1` reads as the integer 1 within any bound. -/
theorem readSpec_one (maxDepth : Nat) : readSpec maxDepth ⟨#[49]⟩ = .ok (.integer 1) :=
  readSpec_ok.mpr ⟨holds_one, by simp [Value.depth]⟩

end ExactJSON
