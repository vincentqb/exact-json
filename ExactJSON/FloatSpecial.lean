module

public import ExactJSON.FloatBits

public section

namespace ExactJSON

namespace FloatText

open Float.Model Float.Model.UnpackedFloat

private theorem toNat_unpackExponent (b : BitVec 64) :
    (unpackExponent (spec := Format.binary64) b).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
  simp [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem unpack_isNaN {b : BitVec 64}
    (h : (UnpackedFloat.unpack Format.binary64 b).isNaN = true) :
    unpackExponent (spec := Format.binary64) b = -1#11 ∧
      unpackMantissa (spec := Format.binary64) b ≠ 0#52 := by
  unfold UnpackedFloat.unpack at h
  simp only at h
  split at h
  · rename_i he
    split at h
    · simp [UnpackedFloat.isNaN] at h
    · rename_i hm
      exact ⟨he, hm⟩
  · split at h
    · split at h <;> simp [UnpackedFloat.isNaN] at h
    · simp [UnpackedFloat.isNaN] at h

private theorem unpack_isInf {b : BitVec 64}
    (h : (UnpackedFloat.unpack Format.binary64 b).isInf = true) :
    unpackExponent (spec := Format.binary64) b = -1#11 ∧
      unpackMantissa (spec := Format.binary64) b = 0#52 := by
  unfold UnpackedFloat.unpack at h
  simp only at h
  split at h
  · rename_i he
    split at h
    · rename_i hm
      exact ⟨he, hm⟩
    · simp [UnpackedFloat.isInf] at h
  · split at h
    · split at h <;> simp [UnpackedFloat.isInf] at h
    · simp [UnpackedFloat.isInf] at h

private theorem isNaN_or_isInf {b : BitVec 64}
    (he : unpackExponent (spec := Format.binary64) b = -1#11) :
    (UnpackedFloat.unpack Format.binary64 b).isNaN = true ∨
      (UnpackedFloat.unpack Format.binary64 b).isInf = true := by
  by_cases hm : unpackMantissa (spec := Format.binary64) b = 0#52
  · exact .inr (by simp [UnpackedFloat.unpack, he, hm, UnpackedFloat.isInf])
  · exact .inl (by simp [UnpackedFloat.unpack, he, hm, UnpackedFloat.isNaN])

private theorem finiteFloat_of_not {x : Float} (hn : x.isNaN = false) (hi : x.isInf = false) :
    finiteFloat x = true := by
  unfold finiteFloat
  rw [bne_iff_ne]
  intro he
  have he : unpackExponent (spec := Format.binary64) x.toModel.toBits.toBitVec = -1#11 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_unpackExponent, show (-1#11 : BitVec 11).toNat = 2047 from rfl]
    exact he
  rcases isNaN_or_isInf he with h | h
  · exact Bool.false_ne_true (hn.symm.trans h)
  · exact Bool.false_ne_true (hi.symm.trans h)

private theorem finiteFloat_of_exponent {x : Float}
    (he : unpackExponent (spec := Format.binary64) x.toModel.toBits.toBitVec = -1#11) : finiteFloat x = false := by
  have h := congrArg BitVec.toNat he
  rw [toNat_unpackExponent, show (-1#11 : BitVec 11).toNat = 2047 from rfl] at h
  unfold finiteFloat
  rw [bne_eq_false_iff_eq]
  exact h

theorem isFinite_eq_finiteFloat (x : Float) : x.isFinite = finiteFloat x := by
  have key : x.isFinite = !(x.isNaN || x.isInf) := by
    show (UnpackedFloat.unpack Format.binary64 x.toModel.toBits.toBitVec).isFinite =
      !((UnpackedFloat.unpack Format.binary64 x.toModel.toBits.toBitVec).isNaN ||
        (UnpackedFloat.unpack Format.binary64 x.toModel.toBits.toBitVec).isInf)
    generalize UnpackedFloat.unpack Format.binary64 x.toModel.toBits.toBitVec = u
    cases u <;> rfl
  rw [key]
  cases hn : x.isNaN
  · cases hi : x.isInf
    · exact (finiteFloat_of_not hn hi).symm
    · exact (finiteFloat_of_exponent (unpack_isInf hi).1).symm
  · exact (finiteFloat_of_exponent (unpack_isNaN hn).1).symm

end FloatText

end ExactJSON
