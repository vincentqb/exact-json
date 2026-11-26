module

public import ExactJSON.StreamLaws
public import ExactJSON.LinesLaws
public import ExactJSON.Printable

public section

namespace ExactJSON

universe u

theorem encode_eq {α : Type u} [ToValue α] (a : α) : encode a = (toValue a).render := rfl

theorem decode_eq {α : Type u} [ToValue α] [FromValue α] (maxDepth : Nat) (b : ByteArray) (a : α) :
    decode maxDepth b = .ok a ↔ ∃ v, Value.read .canonical maxDepth b = .ok v ∧ fromValue? v = .ok a := by
  unfold decode
  constructor
  · intro h
    split at h
    · cases h
    · rename_i v hv
      exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, ha⟩
    rw [hv]
    exact ha

theorem decodeLines_eq {α : Type u} [ToValue α] [FromValue α] (maxDepth : Nat) (b : ByteArray) (as : Array α) :
    decodeLines maxDepth b = .ok as ↔
      ∃ vs, Value.readLines .canonical maxDepth b = .ok vs ∧ vs.toList.mapM fromValue? = .ok as.toList := by
  unfold decodeLines
  constructor
  · intro h
    split at h
    · cases h
    · rename_i vs hvs
      cases hm : vs.toList.mapM (fromValue? : Value → Except String α) with
      | error e =>
        rw [hm] at h
        cases h
      | ok as' =>
        rw [hm] at h
        simp only [Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        exact ⟨vs, hvs, by rw [hm, List.toList_toArray]⟩
  · rintro ⟨vs, hvs, hm⟩
    rw [hvs]
    simp only [hm, Functor.map, Except.map, Array.toArray_toList]

theorem decode_encode {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (maxDepth : Nat) (a : α)
    (h : (toValue a).depth ≤ maxDepth) : decode maxDepth (encode a).toUTF8 = .ok a := by
  rw [decode_eq]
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

private theorem mapM_read_map {α : Type} (f : α → ByteArray) (g : α → Value) (read : ByteArray → Except ReadError Value) :
    ∀ (l : List α), (∀ x ∈ l, read (f x) = .ok (g x)) → (l.map f).mapM read = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [h x List.mem_cons_self, mapM_read_map f g read l (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem readLines_renderLines (maxDepth : Nat) (vs : Array Value) (hv : ∀ v ∈ vs, v.Valid)
    (hd : ∀ v ∈ vs, v.depth ≤ maxDepth) : Value.readLines .canonical maxDepth (Value.renderLines vs).toUTF8 = .ok vs := by
  rw [readLines_framing]
  refine ⟨vs.toList.map fun v => v.render.toUTF8, ?_, ?_, ?_⟩
  · rw [renderLines_eq, show (String.join (vs.toList.map fun v => v.render ++ "\n")) =
      String.join ((vs.toList.map Value.render).map (· ++ "\n")) by simp [Function.comp_def]]
    show (String.join _).toByteArray.data.toList = _
    rw [utf8_lines]
    simp [Function.comp_def]
  · intro l hl
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
    exact bytes_no_lf (fun hc => absurd (printable_render v '\n' hc).1 (by decide))
  · have := mapM_read_map (fun v => v.render.toUTF8) id (Value.read .canonical maxDepth) vs.toList (by
      intro v hvm
      rw [read_spelling]
      exact ⟨⟨hv v (by simpa using hvm), by rw [Value.render_eq_write]; rfl⟩, hd v (by simpa using hvm)⟩)
    simpa using this

private theorem mapM_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (as : List α), (as.map toValue).mapM fromValue? = .ok as
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.mapM_cons, LawfulValue.fromValue_toValue, mapM_toValue as]
    rfl

theorem decodeLines_encode {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (maxDepth : Nat) (as : Array α)
    (h : ∀ a ∈ as, (toValue a).depth ≤ maxDepth) : decodeLines maxDepth (encodeLines as).toUTF8 = .ok as := by
  rw [decodeLines_eq, encodeLines_eq]
  refine ⟨_, readLines_renderLines maxDepth _ ?_ ?_, ?_⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Array.mem_map.mp hv
    exact LawfulValue.toValue_valid a
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hv
    exact h a ha
  · rw [Array.toList_map]
    exact mapM_toValue as.toList

theorem encode_eq_rejects_empty :
    ¬ ∀ {α : Type u} [ToValue α] (a : α), (fun {β : Type u} [ToValue β] (_ : β) => "") a = (toValue a).render := by
  intro h
  have := @h PUnit ⟨fun _ => .null⟩ ⟨⟩
  rw [Value.render_eq_write] at this
  exact absurd this (by decide)

theorem decode_eq_rejects_failure :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] (maxDepth : Nat) (b : ByteArray) (a : α),
      (fun {β : Type u} [ToValue β] [FromValue β] (_ : Nat) (_ : ByteArray) => (Except.error "" : Except String β))
          maxDepth b = .ok a ↔
        ∃ v, Value.read .canonical maxDepth b = .ok v ∧ fromValue? v = .ok a := by
  intro h
  have := (@h PUnit ⟨fun _ => .null⟩ ⟨fun _ => .ok ⟨⟩, id⟩ 0 "null".toUTF8 ⟨⟩).mpr
    ⟨.null, (read_spelling .canonical 0 _ _).mpr ⟨⟨rfl, rfl⟩, Nat.zero_le _⟩, rfl⟩
  cases this

theorem decodeLines_eq_rejects_failure :
    ¬ ∀ {α : Type u} [ToValue α] [FromValue α] (maxDepth : Nat) (b : ByteArray) (as : Array α),
      (fun {β : Type u} [ToValue β] [FromValue β] (_ : Nat) (_ : ByteArray) =>
          (Except.error "" : Except String (Array β))) maxDepth b = .ok as ↔
        ∃ vs, Value.readLines .canonical maxDepth b = .ok vs ∧ vs.toList.mapM fromValue? = .ok as.toList := by
  intro h
  have := (@h PUnit ⟨fun _ => .null⟩ ⟨fun _ => .ok ⟨⟩, id⟩ 0 ByteArray.empty #[]).mpr
    ⟨#[], (readLines_framing .canonical 0 _ _).mpr ⟨[], rfl, by simp, by simp [pure, Except.pure]⟩, rfl⟩
  cases this

end ExactJSON
