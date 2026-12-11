module

public import Solution.ExactJSON.StreamLaws
public import ExactJSON.ReadSpec

/-!
`Value.reader` reads as `readSpec` says: the value that the bytes hold within the bound, or the error at the end of
the longest prefix that such a text begins with, which says why.
-/

public section

namespace ExactJSON

private theorem take_extract (b : ByteArray) (k : Nat) : (b.extract 0 k).data.toList = b.data.toList.take k := by
  simp [ByteArray.data_extract, List.extract_eq_take_drop]

/-- The reader refuses the end of the bytes as the text ending early; and a byte as not UTF-8 exactly when no UTF-8
text begins with the bytes through it, else as no JSON text going on with it. -/
theorem read_refuses_message (maxDepth : Nat) (b : ByteArray) (e : ReadError)
    (h : (Value.reader maxDepth).run b = .error e) :
    (e.offset = b.size ∧ e.message = "the text ends early") ∨
      (e.offset < b.size ∧ Utf8Begins (b.extract 0 (e.offset + 1)) ∧
        e.message = "no JSON text within the depth limit goes on with this character") ∨
      (e.offset < b.size ∧ ¬ Utf8Begins (b.extract 0 (e.offset + 1)) ∧ e.message = "not UTF-8") := by
  obtain ⟨hle, hb, hnext⟩ := read_refuses maxDepth b e h
  rw [Value.run_eq] at h
  cases hf : b.data.toList.foldlM Reader.step (Reader.start maxDepth) with
  | error e' =>
    rw [hf] at h
    cases h
    have hlt : e.offset < b.size := by
      refine Nat.lt_of_le_of_ne hle fun heq => ?_
      rw [heq, ByteArray.extract_zero_size, ← read_begins] at hb
      obtain ⟨r, hr⟩ := hb
      have hr' : b.data.toList.foldlM Reader.step (Reader.start maxDepth) = .ok r := hr
      rw [hf] at hr'
      cases hr'
    have hu : Utf8Begins (b.extract 0 (e.offset + 1)) ↔
        (Utf8.decode (b.data.toList.take (e.offset + 1))).isSome := by
      rw [Utf8Begins, ← Utf8.decode_isSome_iff_fromUTF8, take_extract]
    right
    rw [fold_error_message _ _ _ hf, hu]
    by_cases hd : (Utf8.decode (b.data.toList.take (e.offset + 1))).isSome
    · exact .inl ⟨hlt, hd, by simp [hd]⟩
    · exact .inr ⟨hlt, hd, by simp [hd]⟩
  | ok r =>
    rw [hf] at h
    obtain ⟨offset, u, s⟩ := r
    have hfin : Reader.finish ⟨offset, u, s⟩ = .error e := h
    left
    refine ⟨Nat.le_antisymm hle (Nat.not_lt.mp fun hlt => hnext hlt ?_), ?_⟩
    · have hall : Begins maxDepth (b.extract 0 b.size) := by
        rw [ByteArray.extract_zero_size, ← read_begins]
        exact ⟨_, hf⟩
      exact hall.extract hlt
    · unfold Reader.finish at hfin
      simp only at hfin
      split at hfin
      · cases hfin
      · cases hfin
        rfl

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
    have hm := read_refuses_message maxDepth b e h
    obtain ⟨offset, message⟩ := e
    simp only at hv hm
    subst hv
    rw [readSpec, dite_eq_right hno]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp [h1, h2]
    · simp [Nat.ne_of_lt h1, h2, h3]
    · simp [Nat.ne_of_lt h1, h2, h3]

end ExactJSON
