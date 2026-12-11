module

public import Solution.ExactJSON.StreamLaws
public import Solution.ExactJSON.PlainScan
public import Solution.ExactJSON.RefusalLaws
public import ExactJSON.ReadSpec

/-!
`Value.reader` reads as `readSpec` says: the value that the bytes hold within the bound, or the error at the end of
the longest prefix that such a text begins with, which says why.
-/

public section

namespace ExactJSON

open Rfc8259 (Plain Paired Text)

private theorem take_extract (b : ByteArray) (k : Nat) : (b.extract 0 k).data.toList = b.data.toList.take k := by
  simp [ByteArray.data_extract, List.extract_eq_take_drop]

/-! ### Bytes and characters -/

private theorem BeginsAs.mono {P Q : List Char → Prop} {p : ByteArray} (h : BeginsAs P p)
    (hpq : ∀ cs, P cs → Q cs) : BeginsAs Q p :=
  let ⟨rest, s, hs, hp⟩ := h
  ⟨rest, s, hs, hpq _ hp⟩

/-- The bytes begin a UTF-8 text exactly when the decoder takes them. -/
private theorem utf8Begins_iff (p : ByteArray) : Utf8Begins p ↔ (Utf8.decode p.data.toList).isSome := by
  rw [Utf8.decode_isSome_iff_fromUTF8]
  exact ⟨fun ⟨rest, s, hs, _⟩ => ⟨rest, s, hs⟩, fun ⟨rest, s, hs⟩ => ⟨rest, s, hs, trivial⟩⟩

/-- The bytes are UTF-8 exactly when the decoder ends them outside a character. -/
private theorem fromUTF8_isSome_iff {p : ByteArray} {cs : List Char} {u : Utf8.State}
    (h : Utf8.decode p.data.toList = some (cs, u)) : (String.fromUTF8? p).isSome ↔ u = .idle := by
  constructor
  · intro hs
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
    rw [(decode_idle_iff p s.toList).mpr (by rw [hs, String.ofList_toList]), Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · rintro rfl
    rw [(decode_idle_iff p cs).mp h]
    rfl

/-! ### `refusal`'s conditions

The reason that `refusal` gives at `n`, from the conditions that the bytes through the byte `n` meet. -/

section

variable {d : Nat} {b : ByteArray} {n : Nat}

private theorem refusal_end : refusal d b b.size = if (String.fromUTF8? b).isSome then .early else .inside := by
  simp only [refusal, ↓reduceIte]

private theorem refusal_utf8 (hn : n ≠ b.size) (hu : ¬ Utf8Begins (b.extract 0 (n + 1))) :
    refusal d b n = if (String.fromUTF8? (b.extract 0 n)).isSome then .lead else .continuation := by
  simp only [refusal]
  rw [ite_eq_right hn, ite_eq_left hu]

private theorem refusal_grammar (hn : n ≠ b.size) (hu : Utf8Begins (b.extract 0 (n + 1)))
    (hg : ¬ BeginsAs (fun cs => ∃ t, Plain cs t) (b.extract 0 (n + 1))) : refusal d b n = .grammar := by
  simp only [refusal]
  rw [ite_eq_right hn, ite_eq_right (fun h => h hu), ite_eq_left hg]

private theorem refusal_depth (hn : n ≠ b.size) (ht : BeginsAs (fun cs => ∃ v, Text cs v) (b.extract 0 (n + 1))) :
    refusal d b n = .depth d := by
  simp only [refusal]
  rw [ite_eq_right hn, ite_eq_right (fun h => h (ht.mono fun _ _ => trivial)),
    ite_eq_right (fun h => h (ht.mono fun _ ⟨_, t, hp, _⟩ => ⟨t, hp⟩)), ite_eq_left ht]

private theorem refusal_name (hn : n ≠ b.size)
    (hp : BeginsAs (fun cs => ∃ t, Plain cs t ∧ Paired t) (b.extract 0 (n + 1)))
    (ht : ¬ BeginsAs (fun cs => ∃ v, Text cs v) (b.extract 0 (n + 1))) : refusal d b n = .name := by
  simp only [refusal]
  rw [ite_eq_right hn, ite_eq_right (fun h => h (hp.mono fun _ _ => trivial)),
    ite_eq_right (fun h => h (hp.mono fun _ ⟨t, hp, _⟩ => ⟨t, hp⟩)), ite_eq_right ht, ite_eq_left hp]

private theorem refusal_surrogate (hn : n ≠ b.size) (hp : BeginsAs (fun cs => ∃ t, Plain cs t) (b.extract 0 (n + 1)))
    (hq : ¬ BeginsAs (fun cs => ∃ t, Plain cs t ∧ Paired t) (b.extract 0 (n + 1))) : refusal d b n = .surrogate := by
  simp only [refusal]
  rw [ite_eq_right hn, ite_eq_right (fun h => h (hp.mono fun _ _ => trivial)), ite_eq_right (fun h => h hp),
    ite_eq_right (fun h => hq (h.mono fun _ ⟨_, ht⟩ => ht.paired)), ite_eq_right hq]

end

/-! ### The scanner's reasons -/

/-- The scanner refuses a character by RFC 8259's grammar, for the bound, as a name that its table has, or as
leaving a surrogate unpaired. -/
private theorem Scan.refusal_kinds (s : Scan.State) (c : Char) :
    Scan.refusal s c = .grammar ∨ (∃ k, Scan.refusal s c = .depth k) ∨ Scan.refusal s c = .name ∨
      Scan.refusal s c = .surrogate := by
  unfold Scan.refusal
  repeat' split
  all_goals simp

/-- The scanner refuses the characters past ASCII by RFC 8259's grammar, or as leaving a surrogate unpaired. -/
private theorem Scan.refusalRange_kinds (s : Scan.State) :
    Scan.refusalRange s = .grammar ∨ Scan.refusalRange s = .surrogate := by
  unfold Scan.refusalRange
  split <;> simp

/-! ### The reader's reasons -/

/-- The reader says why it refuses the bytes as `refusal` does, at the byte where it stops. -/
theorem read_refusal (maxDepth : Nat) (b : ByteArray) (e : ReadError)
    (h : (Value.reader maxDepth).run b = .error e) : e.message = (refusal maxDepth b e.offset).message := by
  have hsize : b.data.toList.length = b.size := Array.length_toList
  rw [Value.run_eq] at h
  cases hf : b.data.toList.foldlM Reader.step (Reader.start maxDepth) with
  | ok r =>
    rw [hf] at h
    obtain ⟨hoff, cs, u, hd, hm⟩ := finish_refusal _ _ _ _ hf h
    have hiff := fromUTF8_isSome_iff hd
    rw [hoff, hsize, refusal_end]
    rcases hm with ⟨hu, hm⟩ | ⟨hu, hm⟩
    · rw [ite_eq_left (hiff.mpr hu), hm]
    · rw [ite_eq_right (mt hiff.mp hu), hm]
  | error e' =>
    rw [hf] at h
    cases h
    obtain ⟨hlt, x, cs, u, s, htake, hd, hs, hr⟩ := fold_refusal _ _ _ hf
    rw [hsize] at hlt
    have hn : e.offset ≠ b.size := Nat.ne_of_lt hlt
    have hd₀ : Utf8.decode (b.extract 0 e.offset).data.toList = some (cs, u) := by rw [take_extract]; exact hd
    have hd₁ : Utf8.decode (b.extract 0 (e.offset + 1)).data.toList =
        (Utf8.step u x).map fun t => (cs ++ t.2.toList, t.1) := by
      rw [take_extract, htake, Utf8.decode_append, hd]
      rfl
    rcases hr with ⟨hu, hm⟩ | ⟨bytes, lo, hi, k, hu, hw, hm⟩ | ⟨c, hu, hc, hm⟩
    · -- The decoder refuses the byte: no character begins with it, or it does not go on with the one before it.
      rw [hu, Option.map_none] at hd₁
      rw [hm, refusal_utf8 hn (by rw [utf8Begins_iff, hd₁]; simp)]
      cases u with
      | idle => rw [ite_eq_left ((fromUTF8_isSome_iff hd₀).mpr rfl)]; rfl
      | pending => rw [ite_eq_right (fun h' => nomatch (fromUTF8_isSome_iff hd₀).mp h')]; rfl
    · -- The byte begins or goes on with a character, none of which the scanner takes.
      rw [hu, Option.map_some] at hd₁
      simp only [Option.toList, List.append_nil] at hd₁
      have hbeg := fun (P : List Char → Prop) => beginsAs_pending (P := P) hd₁ nofun
      have hlo := Utf8.pending_low hd₁
      have h80 : ∀ c, (Utf8.State.pending bytes lo hi k).Allows c → 0x80 ≤ c.toNat := fun c hc => by
        have := (Utf8.allows_range hd₁ c).mp hc
        omega
      have hu8 : Utf8Begins (b.extract 0 (e.offset + 1)) := (utf8Begins_iff _).mpr (by rw [hd₁]; rfl)
      rw [hm]
      rcases Scan.refusalRange_kinds s with hw' | hw'
      · rw [hw', refusal_grammar hn hu8 (mt (hbeg _).mp fun ⟨c, hc, h⟩ =>
          Scan.refusalRange_grammar hs hw hw' hlo ((Utf8.allows_range hd₁ c).mp hc) h)]
      · obtain ⟨c, hc, -⟩ := (hbeg _).mp hu8
        rw [hw', refusal_surrogate hn ((hbeg _).mpr ⟨c, hc, Scan.refusalRange_surrogate hs hw' (h80 c hc)⟩)
          (mt (hbeg _).mp fun ⟨c, hc, h⟩ => Scan.refusalRange_unpaired hs hw' (h80 c hc) h)]
    · -- The byte ends a character, which the scanner refuses.
      rw [hu, Option.map_some] at hd₁
      simp only [Option.toList] at hd₁
      have hbeg : ∀ P : List Char → Prop, BeginsAs P (b.extract 0 (e.offset + 1)) ↔ ∃ more, P (cs ++ c :: more) := by
        intro P
        rw [beginsAs_idle hd₁]
        simp only [List.append_assoc, List.singleton_append]
      have hu8 : Utf8Begins (b.extract 0 (e.offset + 1)) := (hbeg _).mpr ⟨[], trivial⟩
      rw [hm]
      rcases Scan.refusal_kinds s c with hw | ⟨k, hw⟩ | hw | hw
      · rw [hw, refusal_grammar hn hu8 (mt (hbeg _).mp (Scan.refusal_grammar hs hc hw))]
      · obtain ⟨rfl, ht⟩ := Scan.refusal_depth hs hc hw
        rw [hw, refusal_depth hn ((hbeg _).mpr ht)]
      · obtain ⟨hp, ht⟩ := Scan.refusal_name hs hc hw
        rw [hw, refusal_name hn ((hbeg _).mpr hp) (mt (hbeg _).mp ht)]
      · rw [hw, refusal_surrogate hn ((hbeg _).mpr (Scan.refusal_surrogate hs hc hw))
          (mt (hbeg _).mp (Scan.refusal_unpaired hs hc hw))]

/-- `Value.reader` reads as `readSpec` says. -/
theorem reader_run (maxDepth : Nat) (b : ByteArray) : (Value.reader maxDepth).run b = readSpec maxDepth b := by
  cases h : (Value.reader maxDepth).run b with
  | ok v => exact (readSpec_ok.mpr ((read_text maxDepth b v).mp h)).symm
  | error e =>
    have hno : ¬ ∃ v, Holds b v ∧ v.depth ≤ maxDepth := fun ⟨v, hv⟩ => by
      rw [(read_text maxDepth b v).mpr hv] at h
      cases h
    obtain ⟨hle, hb, hnext⟩ := read_refuses maxDepth b e h
    have hv : viable maxDepth b = e.offset := viable_eq hle hb hnext
    have hm := read_refusal maxDepth b e h
    obtain ⟨offset, message⟩ := e
    simp only at hv hm
    rw [readSpec, dite_eq_right hno, hv, hm]

end ExactJSON
