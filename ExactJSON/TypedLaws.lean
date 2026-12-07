module

public import ExactJSON.StreamLaws
public import ExactJSON.FramingLaws
public import ExactJSON.LinesLaws
public import ExactJSON.Printable
meta import ExactJSON.Kill

public section

namespace ExactJSON

universe u

theorem encode_eq {α : Type u} [ToValue α] (a : α) : encode a = (toValue a).render := rfl

theorem decode_eq {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) :
    (decode maxDepth b : Except DecodeError α) = match Value.read .canonical maxDepth b with
      | .error e => .error (.read e)
      | .ok v => (fromValue? v).mapError .value :=
  rfl

theorem decodeLines_eq {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) :
    (decodeLines maxDepth b : Except (LinesError DecodeError) (Array α)) = readEachLine (decode maxDepth) b :=
  ByteReader.eachLine_eq (decoder maxDepth) (decode maxDepth) (decode_stream maxDepth) b

theorem decode_ok {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) (a : α) :
    decode maxDepth b = .ok a ↔ ∃ v, Value.read .canonical maxDepth b = .ok v ∧ fromValue? v = .ok a := by
  rw [decode_eq]
  cases Value.read .canonical maxDepth b with
  | error e => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases fromValue? (α := α) v <;> simp [Except.mapError]

theorem decode_encode {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (maxDepth : Nat) (a : α)
    (h : (toValue a).depth ≤ maxDepth) : decode maxDepth (encode a).toUTF8 = .ok a := by
  rw [decode_ok]
  exact ⟨toValue a, (read_spelling _ _ _ _).mpr ⟨⟨LawfulValue.toValue_valid a, by
    rw [encode_eq, Value.render_eq_write]⟩, h⟩, LawfulValue.fromValue_toValue a⟩

private theorem ten_mem_utf8EncodeChar {c : Char} (h : (10 : UInt8) ∈ String.utf8EncodeChar c) : c = '\n' := by
  have key : ∀ n : Nat, (10 : UInt8) = UInt8.ofNat n → n % 256 = 10 := by
    intro n hn
    have := congrArg UInt8.toNat hn
    simp [UInt8.toNat_ofNat] at this
    omega
  unfold String.utf8EncodeChar at h
  simp only at h
  by_cases h1 : c.val.toNat ≤ 127
  · rw [ite_eq_left h1] at h
    have h10 := key _ (List.mem_singleton.mp h)
    apply Char.ext
    apply UInt32.toNat_inj.mp
    show c.val.toNat = 10
    omega
  · rw [ite_eq_right h1] at h
    by_cases h2 : c.val.toNat ≤ 2047
    · rw [ite_eq_left h2] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (have := key _ h; omega)
    · rw [ite_eq_right h2] at h
      by_cases h3 : c.val.toNat ≤ 65535
      · rw [ite_eq_left h3] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> (have := key _ h; omega)
      · rw [ite_eq_right h3] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> (have := key _ h; omega)

private theorem bytes_no_lf {s : String} (h : '\n' ∉ s.toList) : (10 : UInt8) ∉ s.toByteArray.data.toList := by
  intro h10
  rw [← String.ofList_toList (s := s), String.toByteArray_ofList] at h10
  simp only [List.utf8Encode, List.data_toByteArray, List.toList_toArray] at h10
  obtain ⟨c, hc, h10⟩ := List.mem_flatMap.mp h10
  exact h (ten_mem_utf8EncodeChar h10 ▸ hc)

private theorem utf8_lines (l : List String) :
    (String.join (l.map (· ++ "\n"))).toByteArray.data.toList =
      (l.map fun s => s.toByteArray.data.toList ++ [10]).flatten := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, String.join_cons, String.toByteArray_append, ByteArray.toList_data_append, ih,
      List.flatten_cons, List.append_assoc]
    rfl

private theorem eachLine_renderLines {ε : Type} {β : Type u} (f : ByteArray → Except ε β) (vs : Array Value)
    (ws : List β) (h : (vs.toList.map fun v => v.render.toUTF8).mapM f = .ok ws) :
    readEachLine f (Value.renderLines vs).toUTF8 = .ok ws.toArray := by
  rw [readEachLine_ok]
  refine ⟨vs.toList.map fun v => v.render.toUTF8, ?_, ?_, by simpa using h⟩
  · rw [renderLines_eq, show (String.join (vs.toList.map fun v => v.render ++ "\n")) =
      String.join ((vs.toList.map Value.render).map (· ++ "\n")) by simp [Function.comp_def]]
    show (String.join _).toByteArray.data.toList = _
    rw [utf8_lines]
    simp [Function.comp_def]
  · intro l hl
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
    exact bytes_no_lf (fun hc => absurd (printable_render v '\n' hc) (by decide))

private theorem mapM_decode {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (maxDepth : Nat) :
    ∀ (as : List α), (∀ a ∈ as, (toValue a).depth ≤ maxDepth) →
      ((as.map toValue).map fun v => v.render.toUTF8).mapM (decode maxDepth) = .ok as
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [show (toValue a).render = encode a from rfl, decode_encode maxDepth a (h a List.mem_cons_self),
      mapM_decode maxDepth as (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem decodeLines_encode {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (maxDepth : Nat) (as : Array α)
    (h : ∀ a ∈ as, (toValue a).depth ≤ maxDepth) : decodeLines maxDepth (encodeLines as).toUTF8 = .ok as := by
  rw [decodeLines_eq, encodeLines_eq]
  have := eachLine_renderLines (decode maxDepth) (as.map toValue) as.toList (by
    rw [Array.toList_map]
    exact mapM_decode maxDepth as.toList (fun a ha => h a (by simpa using ha)))
  simpa using this

theorem encode_eq_rejects_empty : kill% encode_eq (encode := fun _ => "") := by
  intro h
  have := @h PUnit ⟨fun _ => .null⟩ ⟨⟩
  rw [Value.render_eq_write] at this
  exact absurd this (by decide)

theorem decode_eq_rejects_failure : kill% decode_eq (decode := fun _ _ => .error (.value "")) := by
  intro h
  have := @h PUnit ⟨fun _ => .ok ⟨⟩, id⟩ 0 "null".toUTF8
  rw [(read_spelling .canonical 0 "null".toUTF8 .null).mpr ⟨⟨rfl, rfl⟩, Nat.zero_le _⟩] at this
  cases this

theorem decodeLines_eq_rejects_failure : kill% decodeLines_eq (decodeLines := fun _ _ => .error .unended) := by
  intro h
  cases @h PUnit ⟨fun _ => .ok ⟨⟩, id⟩ 0 ByteArray.empty

end ExactJSON
