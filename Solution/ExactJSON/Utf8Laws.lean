module

public import Solution.ExactJSON.Utf8

public section

namespace ExactJSON

namespace Utf8

private def tail (v : Nat) : Nat → List UInt8
  | 0 => []
  | r + 1 => UInt8.ofNat (0x80 + v / 64 ^ r % 64) :: tail v r

private theorem eq_ofNat_iff {b : UInt8} {m : Nat} : b = UInt8.ofNat m ↔ b.toNat = m % 256 := by
  constructor
  · rintro rfl; simp
  · intro hb; apply UInt8.toNat_inj.mp; rw [hb]; simp

private theorem toNat_le (c : Char) : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 := by
  have h := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at h
  exact h

private theorem toNat_ofNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem encodeChar_eq (c : Char) :
    String.utf8EncodeChar c =
      if c.toNat ≤ 0x7F then [UInt8.ofNat c.toNat]
      else if c.toNat ≤ 0x7FF then UInt8.ofNat (0xC0 + c.toNat / 64) :: tail c.toNat 1
      else if c.toNat ≤ 0xFFFF then UInt8.ofNat (0xE0 + c.toNat / 4096) :: tail c.toNat 2
      else UInt8.ofNat (0xF0 + c.toNat / 262144) :: tail c.toNat 3 := by
  have hv : c.val.toNat ≤ 0x10FFFF := by
    have h := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at h
    omega
  unfold String.utf8EncodeChar
  simp only [tail, Char.toNat]
  split
  · rfl
  · split
    · simp only [List.cons.injEq, and_true]
      constructor <;> congr 1 <;> omega
    · split
      · simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
      · simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> omega

private structure Inv (bytes : List UInt8) (lo hi r : Nat) : Prop where
  le : lo ≤ hi
  low : 0x80 ≤ lo
  valid : ∀ v, lo ≤ v → v ≤ hi → v.isValidChar
  one : 1 ≤ r
  three : r ≤ 3
  same : lo / 64 ^ r = hi / 64 ^ r
  begins : ∀ c : Char, bytes <+: String.utf8EncodeChar c ↔ lo ≤ c.toNat ∧ c.toNat ≤ hi
  encoding : ∀ c : Char, lo ≤ c.toNat → c.toNat ≤ hi → String.utf8EncodeChar c = bytes ++ tail c.toNat r
  nonempty : bytes ≠ []

private theorem singleton_prefix_cons {b x : UInt8} {xs : List UInt8} : [b] <+: x :: xs ↔ b = x := by
  simp

private theorem lead_inv {b : UInt8} {lo hi r : Nat} (h : lead b.toNat = some (lo, hi, r)) : Inv [b] lo hi r := by
  have hb := b.toNat_lt
  unfold lead at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by omega, by omega, fun v _ _ => by unfold Nat.isValidChar; omega, by omega, by omega,
      by simp; omega, fun c => ?_, fun c h1 h2 => ?_, by simp⟩
    · have := toNat_le c
      rw [encodeChar_eq c]
      split <;> (try split) <;> (try split) <;> simp only [singleton_prefix_cons, eq_ofNat_iff, tail] <;> omega
    · rw [encodeChar_eq c, ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.singleton_append, List.cons.injEq, and_true]
      exact (eq_ofNat_iff.mpr (by omega)).symm
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨by split <;> omega, by omega, fun v h1 h2 => ?_, by omega, by omega, ?_, fun c => ?_, fun c h1 h2 => ?_, by simp⟩
      · unfold Nat.isValidChar; split at h2 <;> omega
      · simp; split <;> omega
      · have := toNat_le c
        rw [encodeChar_eq c]
        repeat' split
        all_goals simp only [singleton_prefix_cons, eq_ofNat_iff, tail]
        all_goals omega
      · have := toNat_le c
        rw [encodeChar_eq c, ite_eq_right (by omega), ite_eq_right (by split at h2 <;> omega), ite_eq_left (by split at h2 <;> omega)]
        simp only [List.singleton_append, List.cons.injEq, and_true]
        exact (eq_ofNat_iff.mpr (by split at h2 <;> omega)).symm
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by omega, by omega, fun v h1 h2 => by unfold Nat.isValidChar; omega, by omega, by omega, by simp; omega,
          fun c => ?_, fun c h1 h2 => ?_, by simp⟩
        · have := toNat_le c
          rw [encodeChar_eq c]
          split <;> (try split) <;> (try split) <;> simp only [singleton_prefix_cons, eq_ofNat_iff, tail] <;> omega
        · have := toNat_le c
          rw [encodeChar_eq c, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [List.singleton_append, List.cons.injEq, and_true]
          exact (eq_ofNat_iff.mpr (by omega)).symm
      · simp at h

private theorem tail_succ (v r : Nat) : tail v (r + 1) = UInt8.ofNat (0x80 + v / 64 ^ r % 64) :: tail v r := rfl

private theorem length_tail (v : Nat) : ∀ r, (tail v r).length = r
  | 0 => rfl
  | r + 1 => by simp [tail, length_tail v r]

private theorem append_prefix_iff {bytes : List UInt8} {lo hi r : Nat} (inv : Inv bytes lo hi r) (b : UInt8) (c : Char) :
    bytes ++ [b] <+: String.utf8EncodeChar c ↔
      (lo ≤ c.toNat ∧ c.toNat ≤ hi) ∧ b.toNat = 0x80 + c.toNat / 64 ^ (r - 1) % 64 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := inv.one; omega⟩
  simp only [Nat.add_sub_cancel]
  have hlt : 0x80 + c.toNat / 64 ^ k % 64 < 256 := by omega
  constructor
  · intro h
    have hin := (inv.begins c).mp ((List.prefix_append bytes [b]).trans h)
    refine ⟨hin, ?_⟩
    rw [inv.encoding c hin.1 hin.2, List.prefix_append_right_inj, tail_succ, singleton_prefix_cons, eq_ofNat_iff] at h
    omega
  · rintro ⟨hin, hb⟩
    rw [inv.encoding c hin.1 hin.2, List.prefix_append_right_inj, tail_succ, singleton_prefix_cons, eq_ofNat_iff]
    omega

private theorem narrow_iff {lo hi r n v : Nat} (h1 : 1 ≤ r) (h3 : r ≤ 3) (same : lo / 64 ^ r = hi / 64 ^ r)
    (hn1 : 0x80 ≤ n) (hn2 : n ≤ 0xBF) :
    ((lo ≤ v ∧ v ≤ hi) ∧ n = 0x80 + v / 64 ^ (r - 1) % 64) ↔
      (narrow lo hi r n).1 ≤ v ∧ v ≤ (narrow lo hi r n).2 := by
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
    simp only [narrow, unitOf_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.one_mul, Nat.mul_one] at same ⊢ <;> omega

private theorem narrow_same {lo hi r n : Nat} (h2 : 2 ≤ r) (h3 : r ≤ 3) (same : lo / 64 ^ r = hi / 64 ^ r)
    (hn1 : 0x80 ≤ n) (hn2 : n ≤ 0xBF) (hle : (narrow lo hi r n).1 ≤ (narrow lo hi r n).2) :
    (narrow lo hi r n).1 / 64 ^ (r - 1) = (narrow lo hi r n).2 / 64 ^ (r - 1) := by
  rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl <;>
    simp only [narrow, unitOf_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at same hle ⊢ <;> omega

private theorem narrow_inv {bytes : List UInt8} {lo hi r : Nat} (inv : Inv bytes lo hi r) {b : UInt8}
    (hb : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF) (hle : (narrow lo hi r b.toNat).1 ≤ (narrow lo hi r b.toNat).2)
    (hr : r ≠ 1) : Inv (bytes ++ [b]) (narrow lo hi r b.toNat).1 (narrow lo hi r b.toNat).2 (r - 1) := by
  have key := fun v => narrow_iff (v := v) inv.one inv.three inv.same hb.1 hb.2
  have hlo : lo ≤ (narrow lo hi r b.toNat).1 := by simp only [narrow, unitOf_eq]; omega
  have hhi : (narrow lo hi r b.toNat).2 ≤ hi := by simp only [narrow, unitOf_eq]; omega
  refine ⟨hle, by have := inv.low; omega, fun v h1 h2 => inv.valid v (by omega) (by omega),
    by have := inv.one; omega, by have := inv.three; omega,
    narrow_same (by have := inv.one; omega) inv.three inv.same hb.1 hb.2 hle,
    fun c => (append_prefix_iff inv b c).trans ⟨fun ⟨hin, hn⟩ => (key c.toNat).mp ⟨hin, hn⟩,
      fun h => let ⟨hin, hn⟩ := (key c.toNat).mpr h; ⟨hin, hn⟩⟩,
    fun c h1 h2 => ?_, by simp⟩
  obtain ⟨hin, hn⟩ := (key c.toNat).mpr ⟨h1, h2⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := inv.one; omega⟩
  simp only [Nat.add_sub_cancel] at hn ⊢
  rw [inv.encoding c hin.1 hin.2, tail_succ, List.append_assoc, List.singleton_append]
  congr 2
  exact (eq_ofNat_iff.mpr (by omega)).symm

private theorem narrow_char {bytes : List UInt8} {lo hi : Nat} (inv : Inv bytes lo hi 1) {b : UInt8}
    (hb : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF) (hle : (narrow lo hi 1 b.toNat).1 ≤ (narrow lo hi 1 b.toNat).2) :
    String.utf8EncodeChar (Char.ofNat (narrow lo hi 1 b.toNat).1) = bytes ++ [b] := by
  have key := fun v => narrow_iff (v := v) inv.one inv.three inv.same hb.1 hb.2
  have hlo : lo ≤ (narrow lo hi 1 b.toNat).1 := by simp only [narrow, unitOf_eq]; omega
  have hhi : (narrow lo hi 1 b.toNat).2 ≤ hi := by simp only [narrow, unitOf_eq]; omega
  have hval := inv.valid _ hlo (by omega)
  have hc := toNat_ofNat hval
  obtain ⟨hin, hn⟩ := (key (Char.ofNat (narrow lo hi 1 b.toNat).1).toNat).mpr ⟨by omega, by omega⟩
  rw [inv.encoding _ hin.1 hin.2]
  simp only [tail, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hn ⊢
  congr 2
  exact (eq_ofNat_iff.mpr (by omega)).symm

private theorem ascii {b : UInt8} (h : b.toNat < 0x80) : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have hval : b.toNat.isValidChar := by unfold Nat.isValidChar; omega
  rw [encodeChar_eq, toNat_ofNat hval, ite_eq_left (by omega)]
  congr 1
  exact (eq_ofNat_iff.mpr (by omega)).symm

private theorem lead_none {b : UInt8} (h0 : 0x80 ≤ b.toNat) (h : lead b.toNat = none) (c : Char) :
    ¬ [b] <+: String.utf8EncodeChar c := by
  have hb := b.toNat_lt
  have := toNat_le c
  unfold lead at h
  rw [encodeChar_eq c]
  repeat' split at h
  all_goals try simp at h
  repeat' split
  all_goals simp only [singleton_prefix_cons, eq_ofNat_iff, tail]
  all_goals omega

private theorem continuation_none {bytes : List UInt8} {lo hi r : Nat} (inv : Inv bytes lo hi r) {b : UInt8}
    (h : ¬ ((0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF) ∧ (narrow lo hi r b.toNat).1 ≤ (narrow lo hi r b.toNat).2))
    (c : Char) : ¬ bytes ++ [b] <+: String.utf8EncodeChar c := by
  intro hp
  obtain ⟨hin, hn⟩ := (append_prefix_iff inv b c).mp hp
  have hb : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by omega
  have := (narrow_iff (v := c.toNat) inv.one inv.three inv.same hb.1 hb.2).mp ⟨hin, hn⟩
  exact h ⟨hb, by omega⟩

private def State.Good : State → Prop
  | .idle => True
  | .pending bytes lo hi r => Inv bytes lo hi r

private theorem step_none {st : State} (hg : st.Good) {b : UInt8} (h : step st b = none) (c : Char) :
    ¬ st.bytes ++ [b] <+: String.utf8EncodeChar c := by
  cases st with
  | idle =>
    simp only [step] at h
    split at h
    · simp at h
    · rename_i h0
      cases hl : lead b.toNat with
      | none => exact lead_none (by omega) hl c
      | some t => rw [hl] at h; simp at h
  | pending bytes lo hi r =>
    simp only [State.Good] at hg
    simp only [step] at h
    refine continuation_none hg (fun hc => ?_) c
    rw [ite_eq_left hc.1, ite_eq_left hc.2] at h
    split at h <;> simp at h

private theorem step_pending {st : State} (hg : st.Good) {b : UInt8} {st' : State} (h : step st b = some (st', none)) :
    st'.Good ∧ st'.bytes = st.bytes ++ [b] ∧ st' ≠ .idle := by
  cases st with
  | idle =>
    simp only [step] at h
    split at h
    · simp at h
    · cases hl : lead b.toNat with
      | none => rw [hl] at h; simp at h
      | some t =>
        obtain ⟨lo, hi, r⟩ := t
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨lead_inv hl, rfl, nofun⟩
  | pending bytes lo hi r =>
    simp only [State.Good] at hg
    simp only [step] at h
    split at h
    · rename_i hb
      split at h
      · rename_i hle
        split at h
        · simp at h
        · rename_i hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨narrow_inv hg hb hle hr, rfl, nofun⟩
      · simp at h
    · simp at h

private theorem step_char {st : State} (hg : st.Good) {b : UInt8} {st' : State} {c : Char}
    (h : step st b = some (st', some c)) : st' = .idle ∧ String.utf8EncodeChar c = st.bytes ++ [b] := by
  cases st with
  | idle =>
    simp only [step] at h
    split at h
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, ascii h0⟩
    · cases hl : lead b.toNat with
      | none => rw [hl] at h; simp at h
      | some t => rw [hl] at h; simp at h
  | pending bytes lo hi r =>
    simp only [State.Good] at hg
    simp only [step] at h
    split at h
    · rename_i hb
      split at h
      · rename_i hle
        split at h
        · rename_i hr
          subst hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, narrow_char hg hb hle⟩
        · simp at h
      · simp at h
    · simp at h

private theorem encodeChar_append_inj {c d : Char} {x y : List UInt8}
    (h : String.utf8EncodeChar c ++ x = String.utf8EncodeChar d ++ y) : c = d ∧ x = y := by
  have hc := @ByteArray.utf8DecodeChar?_utf8EncodeChar_append x.toByteArray c
  have hd := @ByteArray.utf8DecodeChar?_utf8EncodeChar_append y.toByteArray d
  have he : (String.utf8EncodeChar c).toByteArray ++ x.toByteArray =
      (String.utf8EncodeChar d).toByteArray ++ y.toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    simp only [ByteArray.data_append, Array.toList_append, List.toList_data_toByteArray] at *
    simp [h]
  rw [he, hd] at hc
  cases hc
  exact ⟨rfl, List.append_cancel_left h⟩

private theorem eq_of_encodeChar_prefix {c d : Char} (h : String.utf8EncodeChar c <+: String.utf8EncodeChar d) : c = d := by
  obtain ⟨t, ht⟩ := h
  exact (encodeChar_append_inj (y := []) (by simpa using ht)).1

theorem encode_nil : encode [] = [] := rfl

theorem encode_cons (c : Char) (cs : List Char) : encode (c :: cs) = String.utf8EncodeChar c ++ encode cs := by
  simp [encode]

theorem encode_append (cs ds : List Char) : encode (cs ++ ds) = encode cs ++ encode ds := by
  simp [encode]

theorem encode_append_inj : ∀ {cs : List Char} {x : List UInt8} {ds : List Char},
    encode cs ++ x = encode ds → ∃ es, ds = cs ++ es ∧ x = encode es
  | [], x, ds, h => ⟨ds, rfl, by simpa [encode_nil] using h⟩
  | c :: cs, x, [], h => by
    rw [encode_cons, encode_nil, List.append_assoc, List.append_eq_nil_iff] at h
    exact absurd h.1 String.utf8EncodeChar_ne_nil
  | c :: cs, x, d :: ds, h => by
    rw [encode_cons, encode_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := encodeChar_append_inj h
    obtain ⟨es, rfl, rfl⟩ := encode_append_inj h'
    exact ⟨es, rfl, rfl⟩

theorem decode_nil : decode [] = some ([], .idle) := rfl

theorem decode_append (p : List UInt8) (b : UInt8) : decode (p ++ [b]) = push (decode p) b := by
  simp [decode, List.foldl_append]

private theorem foldl_push_none : ∀ p : List UInt8, p.foldl push none = none
  | [] => rfl
  | _ :: p => foldl_push_none p

private theorem push_some {p₀ : List UInt8} {cs₀ : List Char} {st₀ : State} (hp₀ : p₀ = encode cs₀ ++ st₀.bytes)
    (hg₀ : st₀.Good) {b : UInt8} {cs : List Char} {st : State} (h : push (some (cs₀, st₀)) b = some (cs, st)) :
    p₀ ++ [b] = encode cs ++ st.bytes ∧ st.Good := by
  simp only [push] at h
  cases hs : step st₀ b with
  | none => rw [hs] at h; simp at h
  | some u =>
    obtain ⟨st₁, oc⟩ := u
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases oc with
    | none =>
      obtain ⟨hg₁, hb₁, -⟩ := step_pending hg₀ hs
      refine ⟨?_, hg₁⟩
      rw [hp₀, hb₁]
      simp
    | some c =>
      obtain ⟨rfl, he⟩ := step_char hg₀ hs
      refine ⟨?_, trivial⟩
      rw [hp₀, encode_append]
      simp [encode_cons, encode_nil, he, State.bytes]

private theorem foldl_push_some : ∀ (p p₀ : List UInt8) (cs₀ : List Char) (st₀ : State),
    p₀ = encode cs₀ ++ st₀.bytes → st₀.Good → ∀ {cs : List Char} {st : State},
      p.foldl push (some (cs₀, st₀)) = some (cs, st) → p₀ ++ p = encode cs ++ st.bytes ∧ st.Good
  | [], p₀, cs₀, st₀, hp₀, hg₀, cs, st, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hp₀, hg₀⟩
  | b :: p, p₀, cs₀, st₀, hp₀, hg₀, cs, st, h => by
    simp only [List.foldl_cons] at h
    cases hb : push (some (cs₀, st₀)) b with
    | none => rw [hb, foldl_push_none] at h; cases h
    | some t =>
      obtain ⟨cs₁, st₁⟩ := t
      rw [hb] at h
      obtain ⟨hp₁, hg₁⟩ := push_some hp₀ hg₀ hb
      have := foldl_push_some p (p₀ ++ [b]) cs₁ st₁ hp₁ hg₁ h
      simpa using this

private theorem decode_some {p : List UInt8} {cs : List Char} {st : State} (h : decode p = some (cs, st)) :
    p = encode cs ++ st.bytes ∧ st.Good := by
  simpa using foldl_push_some p [] [] .idle rfl trivial h

private theorem inv_char {bytes : List UInt8} {lo hi r : Nat} (inv : Inv bytes lo hi r) :
    lo.isValidChar ∧ (Char.ofNat lo).toNat = lo ∧ String.utf8EncodeChar (Char.ofNat lo) = bytes ++ tail lo r := by
  have hval := inv.valid lo (Nat.le_refl lo) inv.le
  have hc := toNat_ofNat hval
  refine ⟨hval, hc, ?_⟩
  rw [inv.encoding _ (by omega) (by have := inv.le; omega), hc]

private theorem allows_longer {st : State} (hg : st.Good) {e : Char} (h : st.Allows e) :
    st.bytes.length < (String.utf8EncodeChar e).length := by
  cases st with
  | idle =>
    simp only [State.bytes, List.length_nil]
    exact List.length_pos_iff.mpr String.utf8EncodeChar_ne_nil
  | pending bytes lo hi r =>
    simp only [State.Good] at hg
    simp only [State.Allows, State.bytes] at h ⊢
    have hin := (hg.begins e).mp h
    rw [hg.encoding e hin.1 hin.2, List.length_append, length_tail]
    have := hg.one
    omega

private theorem allows_of_append {st : State} (hg : st.Good) {x : List UInt8} {e : Char} {es : List Char}
    (h : st.bytes ++ x = String.utf8EncodeChar e ++ encode es) : st.Allows e := by
  cases st with
  | idle => exact List.nil_prefix
  | pending bytes lo hi r =>
    simp only [State.Good] at hg
    simp only [State.Allows, State.bytes] at h ⊢
    have h₁ : bytes <+: String.utf8EncodeChar e ++ encode es := ⟨x, h⟩
    have h₂ : String.utf8EncodeChar e <+: String.utf8EncodeChar e ++ encode es := List.prefix_append _ _
    rcases List.prefix_or_prefix_of_prefix h₁ h₂ with h₃ | h₃
    · exact h₃
    · obtain ⟨-, hc, he⟩ := inv_char hg
      have h₄ : String.utf8EncodeChar e <+: String.utf8EncodeChar (Char.ofNat lo) :=
        h₃.trans (by rw [he]; exact List.prefix_append _ _)
      have h₅ := eq_of_encodeChar_prefix h₄
      have hl := h₃.length_le
      rw [h₅, he, List.length_append, length_tail] at hl
      have := hg.one
      omega

private theorem foldl_push_isSome : ∀ (p p₀ : List UInt8) (cs₀ : List Char) (st₀ : State),
    p₀ = encode cs₀ ++ st₀.bytes → st₀.Good → (∃ rest ds, p₀ ++ p ++ rest = encode ds) →
      (p.foldl push (some (cs₀, st₀))).isSome
  | [], _, _, _, _, _, _ => rfl
  | b :: p, p₀, cs₀, st₀, hp₀, hg₀, ⟨rest, ds, h⟩ => by
    simp only [List.foldl_cons]
    cases hs : step st₀ b with
    | none =>
      exfalso
      rw [hp₀, List.append_assoc, List.append_assoc] at h
      obtain ⟨es, -, hes⟩ := encode_append_inj h
      cases es with
      | nil => simp [encode_nil] at hes
      | cons e es =>
        rw [encode_cons] at hes
        have ha := allows_of_append hg₀ (x := b :: p ++ rest) (by rw [← hes])
        have hlen := allows_longer hg₀ ha
        have h₁ : st₀.bytes ++ [b] <+: String.utf8EncodeChar e ++ encode es := ⟨p ++ rest, by rw [← hes]; simp⟩
        have h₂ : String.utf8EncodeChar e <+: String.utf8EncodeChar e ++ encode es := List.prefix_append _ _
        have h₃ : st₀.bytes ++ [b] <+: String.utf8EncodeChar e :=
          List.prefix_of_prefix_length_le h₁ h₂ (by simp only [List.length_append, List.length_singleton]; omega)
        exact step_none hg₀ hs e h₃
    | some u =>
      obtain ⟨st₁, oc⟩ := u
      have hb : push (some (cs₀, st₀)) b = some (cs₀ ++ oc.toList, st₁) := by simp [push, hs]
      rw [hb]
      obtain ⟨hp₁, hg₁⟩ := push_some hp₀ hg₀ hb
      exact foldl_push_isSome p (p₀ ++ [b]) _ _ hp₁ hg₁ ⟨rest, ds, by simpa using h⟩

private theorem decode_isSome_iff (p : List UInt8) : (decode p).isSome ↔ ∃ rest cs, p ++ rest = encode cs := by
  constructor
  · intro h
    obtain ⟨⟨cs, st⟩, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hp, hg⟩ := decode_some hd
    cases st with
    | idle => exact ⟨[], cs, by simpa [State.bytes] using hp⟩
    | pending bytes lo hi r =>
      simp only [State.Good] at hg
      obtain ⟨-, -, he⟩ := inv_char hg
      refine ⟨tail lo r, cs ++ [Char.ofNat lo], ?_⟩
      rw [hp, encode_append, encode_cons, encode_nil, he]
      simp [State.bytes]
  · intro h
    exact foldl_push_isSome p [] [] .idle rfl trivial (by simpa using h)

private theorem decode_extend {p : List UInt8} {cs : List Char} {st : State} (h : decode p = some (cs, st))
    (more : List Char) :
    (∃ rest, p ++ rest = encode (cs ++ more)) ↔ (more = [] ∧ st = .idle) ∨ ∃ c more', more = c :: more' ∧ st.Allows c := by
  obtain ⟨hp, hg⟩ := decode_some h
  subst hp
  constructor
  · rintro ⟨rest, hr⟩
    rw [encode_append, List.append_assoc] at hr
    have hr := List.append_cancel_left hr
    cases more with
    | nil =>
      left
      refine ⟨rfl, ?_⟩
      rw [encode_nil, List.append_eq_nil_iff] at hr
      cases st with
      | idle => rfl
      | pending bytes lo hi r =>
        simp only [State.Good] at hg
        exact absurd hr.1 hg.nonempty
    | cons c more' =>
      right
      rw [encode_cons] at hr
      exact ⟨c, more', rfl, allows_of_append hg hr⟩
  · rintro (⟨rfl, rfl⟩ | ⟨c, more', rfl, ⟨t, ht⟩⟩)
    · exact ⟨[], by simp [State.bytes]⟩
    · refine ⟨t ++ encode more', ?_⟩
      rw [encode_append, encode_cons, ← ht]
      simp

theorem decode_eq {p : List UInt8} {cs : List Char} {st : State} (h : decode p = some (cs, st)) :
    p = encode cs ++ st.bytes :=
  (decode_some h).1

private theorem encode_eq_toUTF8 (cs : List Char) : encode cs = (String.ofList cs).toUTF8.data.toList := by
  simp [encode, List.utf8Encode]

private theorem fromUTF8?_eq_some {b : ByteArray} {s : String} : String.fromUTF8? b = some s ↔ b = s.toByteArray := by
  unfold String.fromUTF8?
  constructor
  · intro h
    split at h
    · cases h
      rfl
    · cases h
  · rintro rfl
    rw [dite_eq_left s.isValidUTF8]
    rfl

theorem toList_toUTF8 (s : String) : s.toUTF8.data.toList = encode s.toList := by
  rw [encode_eq_toUTF8, String.ofList_toList]

theorem fromUTF8?_eq_some_iff {b : ByteArray} {s : String} :
    String.fromUTF8? b = some s ↔ b.data.toList = encode s.toList := by
  rw [fromUTF8?_eq_some, ← toList_toUTF8, String.toUTF8_eq_toByteArray]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact ByteArray.ext (Array.ext' h)

theorem decode_isSome_iff_fromUTF8 (p : ByteArray) :
    (decode p.data.toList).isSome ↔ ∃ rest s, String.fromUTF8? (p ++ rest) = some s := by
  rw [decode_isSome_iff]
  constructor
  · rintro ⟨rest, cs, h⟩
    refine ⟨rest.toByteArray, String.ofList cs, ?_⟩
    rw [fromUTF8?_eq_some_iff, String.toList_ofList]
    simpa [ByteArray.data_append] using h
  · rintro ⟨rest, s, h⟩
    rw [fromUTF8?_eq_some_iff] at h
    exact ⟨rest.data.toList, s.toList, by simpa [ByteArray.data_append] using h⟩

theorem decode_extend_fromUTF8 {p : ByteArray} {cs : List Char} {st : State} (h : decode p.data.toList = some (cs, st))
    (more : List Char) :
    (∃ rest, String.fromUTF8? (p ++ rest) = some (String.ofList (cs ++ more))) ↔
      (more = [] ∧ st = .idle) ∨ ∃ c more', more = c :: more' ∧ st.Allows c := by
  rw [← decode_extend h more]
  constructor
  · rintro ⟨rest, hr⟩
    rw [fromUTF8?_eq_some_iff, String.toList_ofList] at hr
    exact ⟨rest.data.toList, by simpa [ByteArray.data_append] using hr⟩
  · rintro ⟨rest, hr⟩
    refine ⟨rest.toByteArray, ?_⟩
    rw [fromUTF8?_eq_some_iff, String.toList_ofList]
    simpa [ByteArray.data_append] using hr

theorem decode_encode (cs : List Char) : decode (encode cs) = some (cs, .idle) := by
  obtain ⟨⟨cs', st⟩, h⟩ : ∃ t, decode (encode cs) = some t :=
    Option.isSome_iff_exists.mp ((decode_isSome_iff _).mpr ⟨[], cs, by simp⟩)
  obtain ⟨hp, hg⟩ := decode_some h
  obtain ⟨es, rfl, hes⟩ := encode_append_inj hp.symm
  rcases (decode_extend h es).mp ⟨[], by simp⟩ with ⟨rfl, rfl⟩ | ⟨c, more, rfl, hc⟩
  · simpa using h
  · have := allows_longer hg hc
    rw [hes, encode_cons, List.length_append] at this
    omega

theorem allows_range {p : List UInt8} {cs : List Char} {bytes : List UInt8} {lo hi r : Nat}
    (h : decode p = some (cs, .pending bytes lo hi r)) (c : Char) :
    (State.pending bytes lo hi r).Allows c ↔ lo ≤ c.toNat ∧ c.toNat ≤ hi :=
  (decode_some h).2.begins c

theorem pending_low {p : List UInt8} {cs : List Char} {bytes : List UInt8} {lo hi r : Nat}
    (h : decode p = some (cs, .pending bytes lo hi r)) : 0x80 ≤ lo :=
  (decode_some h).2.low

theorem encode_map_ascii : ∀ (cs : List Char), (∀ x ∈ encode cs, x.toNat < 0x80) →
    (encode cs).map (fun x => Char.ofNat x.toNat) = cs
  | [], _ => rfl
  | c :: cs, h => by
    have hmem : ∀ x ∈ String.utf8EncodeChar c, x.toNat < 0x80 := fun x hx =>
      h x (by simp only [encode, List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hrest : ∀ x ∈ encode cs, x.toNat < 0x80 := fun x hx =>
      h x (by simp only [encode, List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hv : c.toNat ≤ 0x10FFFF := by have := toNat_le c; omega
    have hc : c.toNat ≤ 0x7F := by
      rw [encodeChar_eq] at hmem
      split at hmem
      · assumption
      · split at hmem
        · have := hmem _ (List.mem_cons_self ..)
          simp at this
          omega
        · split at hmem
          · have := hmem _ (List.mem_cons_self ..)
            simp at this
            omega
          · have := hmem _ (List.mem_cons_self ..)
            simp at this
            omega
    have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
      rw [encodeChar_eq, ite_eq_left hc]
    have ih := encode_map_ascii cs hrest
    simp only [encode, List.flatMap_cons, he, List.singleton_append, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    have hn : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
    rw [hn, Char.ofNat_toNat]

end Utf8

end ExactJSON
