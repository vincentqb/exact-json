module

@[expose] public section

namespace ExactJSON

namespace Ascii

theorem encodeChar {x : UInt8} (h : x.toNat < 0x80) : String.utf8EncodeChar (Char.ofNat x.toNat) = [x] := by
  have hv : x.toNat.isValidChar := by unfold Nat.isValidChar; omega
  have hs : (Char.ofNat x.toNat).utf8Size = 1 := by
    simp [Char.utf8Size, Char.ofNat, hv, Char.ofNatAux]
    intro h'
    have := UInt32.lt_iff_toNat_lt.mp h'
    simp at this
    omega
  rw [String.utf8EncodeChar_eq_singleton hs]
  congr 1
  apply UInt8.toNat_inj.mp
  simp [Char.ofNat, hv, Char.ofNatAux]

theorem flatMap_encode : ∀ {xs : List UInt8}, (∀ x ∈ xs, x.toNat < 0x80) →
    (xs.map fun x => Char.ofNat x.toNat).flatMap String.utf8EncodeChar = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.flatMap_cons, encodeChar (h x List.mem_cons_self),
      flatMap_encode fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem utf8Encode_eq : ∀ m : List Char, m.utf8Encode = (m.flatMap String.utf8EncodeChar).toByteArray
  | [] => List.utf8Encode_nil
  | c :: m => by
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, utf8Encode_eq m, List.flatMap_cons, List.toByteArray_append]

theorem valid {xs : List UInt8} (h : ∀ x ∈ xs, x.toNat < 0x80) : ByteArray.IsValidUTF8 ⟨⟨xs⟩⟩ := by
  refine ⟨xs.map fun x => Char.ofNat x.toNat, ?_⟩
  rw [utf8Encode_eq, flatMap_encode h]
  exact ByteArray.ext List.data_toByteArray.symm

theorem foldl_push {xs : List UInt8} (h : ∀ x ∈ xs, x.toNat < 0x80) (held : String) (v : ByteArray.IsValidUTF8 ⟨⟨xs⟩⟩) :
    xs.foldl (fun s x => s.push (Char.ofNat x.toNat)) held = held ++ String.ofByteArray ⟨⟨xs⟩⟩ v := by
  rw [← String.toByteArray_inj]
  induction xs generalizing held with
  | nil => exact ByteArray.append_empty.symm
  | cons x xs ih =>
    have h' : ∀ y ∈ xs, y.toNat < 0x80 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, ih h' _ (valid h')]
    simp only [String.toByteArray_append, String.toByteArray_push, List.utf8Encode_singleton,
      encodeChar (h x List.mem_cons_self), ByteArray.append_assoc]
    rfl

end Ascii

end ExactJSON
