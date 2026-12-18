module

public import ExactJSON.TextLaws

@[expose] public section

namespace ExactJSON

def BeginsAs (P : List Char → Prop) (p : ByteArray) : Prop := ∃ rest s, String.fromUTF8? (p ++ rest) = some s ∧ P s.toList

abbrev Utf8Begins (p : ByteArray) : Prop := BeginsAs (fun _ => True) p

open Classical in
noncomputable def viable (maxDepth : Nat) (b : ByteArray) : Nat := go 0
where
  go (n : Nat) : Nat :=
    if h : n < b.size ∧ Begins maxDepth (b.extract 0 (n + 1)) then go (n + 1) else n
  termination_by b.size - n
  decreasing_by exact Nat.sub_lt_sub_left h.1 (Nat.lt_succ_self n)

inductive Refusal where
  | early
  | inside
  | lead
  | continuation
  | grammar
  | depth (maxDepth : Nat)
  | name
  | surrogate
  deriving DecidableEq, Repr

def Refusal.message : Refusal → String
  | .early => "the text ends early"
  | .inside => "not UTF-8: the text ends inside a character"
  | .lead => "not UTF-8: no character begins with this byte"
  | .continuation => "not UTF-8: this byte does not go on with the character before it"
  | .grammar => "no JSON text goes on with this byte"
  | .depth maxDepth => s!"values nested deeper than {maxDepth} are refused"
  | .name => "the table already has this name"
  | .surrogate => "the string holds an unpaired surrogate"

open Classical in
noncomputable def refusal (maxDepth : Nat) (b : ByteArray) (n : Nat) : Refusal :=
  let p := b.extract 0 (n + 1)
  if n = b.size then (if (String.fromUTF8? b).isSome then .early else .inside)
  else if ¬ Utf8Begins p then (if (String.fromUTF8? (b.extract 0 n)).isSome then .lead else .continuation)
  else if ¬ BeginsAs (fun cs => ∃ t, Rfc8259.Plain cs t) p then .grammar
  else if BeginsAs (fun cs => ∃ v, Rfc8259.Text cs v) p then .depth maxDepth
  else if BeginsAs (fun cs => ∃ t, Rfc8259.Plain cs t ∧ Rfc8259.Paired t) p then .name
  else .surrogate

open Classical in
noncomputable def readSpec (maxDepth : Nat) (b : ByteArray) : Except ReadError Value :=
  if h : ∃ v, Holds b v ∧ v.depth ≤ maxDepth then .ok h.choose
  else .error ⟨viable maxDepth b, (refusal maxDepth b (viable maxDepth b)).message⟩

theorem Holds.unique {b : ByteArray} {v w : Value} (hv : Holds b v) (hw : Holds b w) : v = w := by
  obtain ⟨s, hs, hv⟩ := hv
  obtain ⟨t, ht, hw⟩ := hw
  rw [hs, Option.some.injEq] at ht
  subst ht
  rw [← Rfc8259.read?_iff_text] at hv hw
  rw [hv, Option.some.injEq] at hw
  exact hw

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

theorem Begins.extract {maxDepth : Nat} {b : ByteArray} {m n : Nat} (h : Begins maxDepth (b.extract 0 m))
    (hn : n ≤ m) : Begins maxDepth (b.extract 0 n) := by
  obtain ⟨rest, v, hv, hd⟩ := h
  refine ⟨b.extract n m ++ rest, v, ?_, hd⟩
  rw [← ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract n (Nat.zero_le n) hn]
  exact hv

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

theorem begins_empty (maxDepth : Nat) : Begins maxDepth .empty := by
  refine ⟨⟨#[110, 117, 108, 108]⟩, .null, ⟨"null", by decide, ?_⟩, by simp [Value.depth]⟩
  exact Rfc8259.text_iff_strict.mpr ⟨[], _, [], rfl, by simp [Rfc8259.Ws], .null, by simp [Rfc8259.Ws]⟩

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

theorem holds_one : Holds ⟨#[49]⟩ (.integer 1) := by
  refine ⟨"1", by decide, ?_⟩
  refine Rfc8259.text_iff_strict.mpr ⟨[], ['1'], [], rfl, by simp [Rfc8259.Ws], .number ?_, by simp [Rfc8259.Ws]⟩
  refine ⟨false, ['1'], [], [], none, none, rfl, ⟨⟨by simp, by decide⟩, by simp⟩, .none, .none, ?_⟩
  simp [Rfc8259.numberOf, Rfc8259.digitsValue_eq, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]

theorem begins_one (maxDepth : Nat) : Begins maxDepth ⟨#[49]⟩ :=
  ⟨.empty, .integer 1, by simpa using holds_one, by simp [Value.depth]⟩

theorem readSpec_one (maxDepth : Nat) : readSpec maxDepth ⟨#[49]⟩ = .ok (.integer 1) :=
  readSpec_ok.mpr ⟨holds_one, by simp [Value.depth]⟩

end ExactJSON
