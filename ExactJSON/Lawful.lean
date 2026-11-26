module

public import ExactJSON.CodecLaws
public import ExactJSON.DateTimeLaws
public import ExactJSON.FloatCodec

public section

namespace ExactJSON

universe u

theorem LawfulValue.exactCodec {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ExactCodec (toValue : α → Value) :=
  fun a => ⟨rfl, fun w => ⟨LawfulValue.fromValue_exact a w, fun h => h ▸ LawfulValue.fromValue_toValue a⟩⟩

theorem lawfulValue_iff {α : Type u} [ToValue α] [FromValue α] :
    LawfulValue α ↔ ExactCodec (toValue : α → Value) ∧ ∀ a : α, (toValue a).Valid :=
  ⟨fun _ => ⟨LawfulValue.exactCodec, LawfulValue.toValue_valid⟩,
    fun ⟨h, hv⟩ => ⟨fun a => ((h a).2 _).mpr rfl, hv, fun a w => ((h a).2 w).mp⟩⟩

private theorem lawful_of_codec {α : Type u} [ToValue α] [FromValue α] {f : α → Value}
    (h : ExactCodec f) (hv : ∀ a, (f a).Valid) : LawfulValue α :=
  lawfulValue_iff.mpr ⟨fun a => ⟨rfl, fun w => (h a).1 ▸ (h a).2 w⟩, fun a => (h a).1 ▸ hv a⟩

instance : LawfulValue String := lawful_of_codec codec_string fun _ => rfl
instance : LawfulValue Bool := lawful_of_codec codec_bool fun _ => rfl
instance : LawfulValue Int := lawful_of_codec codec_int fun _ => rfl
instance : LawfulValue Nat := lawful_of_codec codec_nat fun _ => rfl
instance : LawfulValue UInt8 := lawful_of_codec codec_uInt8 fun _ => rfl
instance : LawfulValue UInt16 := lawful_of_codec codec_uInt16 fun _ => rfl
instance : LawfulValue UInt32 := lawful_of_codec codec_uInt32 fun _ => rfl
instance : LawfulValue UInt64 := lawful_of_codec codec_uInt64 fun _ => rfl
instance : LawfulValue Int8 := lawful_of_codec codec_int8 fun _ => rfl
instance : LawfulValue Int16 := lawful_of_codec codec_int16 fun _ => rfl
instance : LawfulValue Int32 := lawful_of_codec codec_int32 fun _ => rfl
instance : LawfulValue Int64 := lawful_of_codec codec_int64 fun _ => rfl
instance : LawfulValue Char := lawful_of_codec codec_char fun _ => rfl
instance : LawfulValue Decimal := lawful_of_codec codec_decimal fun _ => rfl

instance : LawfulValue Float where
  fromValue_toValue x := ((codec_float x).2 _).mpr rfl
  fromValue_exact x w := ((codec_float x).2 w).mp
  toValue_valid x := by
    have h := (codec_float x).1
    by_cases hn : x.isNaN = true
    · rw [ite_eq_left hn] at h
      rw [h]
      rfl
    · rw [ite_eq_right hn] at h
      by_cases hi : x.isInf = true
      · rw [ite_eq_left hi] at h
        rw [h]
        rfl
      · rw [ite_eq_right hi] at h
        obtain ⟨d, hd, -⟩ := h
        rw [hd]
        rfl

private theorem mapM_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (xs : List α), (xs.map toValue).mapM fromValue? = .ok xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.mapM_cons, LawfulValue.fromValue_toValue, mapM_toValue xs]
    rfl

private theorem mapM_inv {γ : Type} {δ : Type u} {f : γ → Except String δ} {g : δ → γ}
    (hf : ∀ c d, f c = .ok d → c = g d) : ∀ {cs : List γ} {ds : List δ}, cs.mapM f = .ok ds → cs = ds.map g
  | [], _, h => by cases h; rfl
  | c :: cs, _, h => by
    rw [List.mapM_cons] at h
    cases hc : f c with
    | error e => rw [hc] at h; cases h
    | ok d =>
      cases hcs : cs.mapM f with
      | error e => rw [hc, hcs] at h; cases h
      | ok ds =>
        rw [hc, hcs] at h
        cases h
        rw [hf c d hc, mapM_inv hf hcs]
        rfl

private theorem mapM_exact {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] {vs : List Value} {xs : List α}
    (h : vs.mapM fromValue? = .ok xs) : vs = xs.map toValue :=
  mapM_inv (fun v a => LawfulValue.fromValue_exact a v) h

private theorem itemsValid_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (xs : List α), itemsValid (xs.map toValue) = true
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, itemsValid, LawfulValue.toValue_valid x, itemsValid_toValue xs, Bool.and_self]

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (Array α) where
  fromValue_toValue xs := ((codec_array xs).2 _).mpr ⟨_, (codec_array xs).1, by simpa using mapM_toValue xs.toList⟩
  toValue_valid xs := by
    rw [(codec_array xs).1]
    simpa [Value.Valid, Value.isValid] using itemsValid_toValue xs.toList
  fromValue_exact xs w h := by
    obtain ⟨vs, rfl, hvs⟩ := ((codec_array xs).2 w).mp h
    rw [(codec_array xs).1, Array.toList_inj.mp ((mapM_exact hvs).trans (Array.toList_map ..).symm)]

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (List α) where
  fromValue_toValue xs := ((codec_list xs).2 _).mpr ⟨_, (codec_list xs).1, by simpa using mapM_toValue xs⟩
  toValue_valid xs := by
    rw [(codec_list xs).1]
    simpa [Value.Valid, Value.isValid] using itemsValid_toValue xs
  fromValue_exact xs w h := by
    obtain ⟨vs, rfl, hvs⟩ := ((codec_list xs).2 w).mp h
    rw [(codec_list xs).1, ← mapM_exact hvs]

instance {α β : Type u} [ToValue α] [FromValue α] [LawfulValue α] [ToValue β] [FromValue β] [LawfulValue β] :
    LawfulValue (α × β) where
  fromValue_toValue p :=
    ((codec_prod p.1 p.2).2 _).mpr ⟨_, _, (codec_prod p.1 p.2).1, LawfulValue.fromValue_toValue p.1,
      LawfulValue.fromValue_toValue p.2⟩
  toValue_valid p := by
    rw [(codec_prod p.1 p.2).1]
    simp [Value.Valid, Value.isValid, itemsValid, LawfulValue.toValue_valid p.1, LawfulValue.toValue_valid p.2]
  fromValue_exact p w h := by
    obtain ⟨va, vb, rfl, ha, hb⟩ := ((codec_prod p.1 p.2).2 w).mp h
    rw [(codec_prod p.1 p.2).1, LawfulValue.fromValue_exact p.1 va ha, LawfulValue.fromValue_exact p.2 vb hb]

instance {α : Type u} [ToValue α] [FromValue α] [NotNull α] [LawfulValue α] : LawfulValue (Option α) where
  fromValue_toValue o := by
    apply ((codec_option o).2 _).mpr
    rw [(codec_option o).1]
    cases o with
    | none => rfl
    | some a => exact ⟨NotNull.toValue_ne_null a, LawfulValue.fromValue_toValue a⟩
  toValue_valid o := by
    rw [(codec_option o).1]
    cases o with
    | none => rfl
    | some a => exact LawfulValue.toValue_valid a
  fromValue_exact o w h := by
    have hw := ((codec_option o).2 w).mp h
    rw [(codec_option o).1]
    cases o with
    | none => exact hw
    | some a => exact LawfulValue.fromValue_exact a w hw.2

private theorem membersValid_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (l : List (String × α)), membersValid (l.map fun (k, a) => (k, toValue a)) = true
  | [] => rfl
  | (k, a) :: l => by
    simp only [List.map_cons, membersValid, LawfulValue.toValue_valid a, membersValid_toValue l, Bool.and_self]

private theorem mapM_members_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (l : List (String × α)),
      (l.map fun (k, a) => (k, toValue a)).mapM (fun (k, v) => (k, ·) <$> fromValue? v) = .ok l
  | [] => rfl
  | (k, a) :: l => by
    simp only [List.map_cons, List.mapM_cons, LawfulValue.fromValue_toValue, mapM_members_toValue l]
    rfl

private theorem mapM_members_exact {α : Type u} [ToValue α] [FromValue α] [LawfulValue α]
    {ms : List (String × Value)} {l : List (String × α)}
    (h : ms.mapM (fun (k, v) => (k, ·) <$> fromValue? v) = .ok l) : ms = l.map fun (k, a) => (k, toValue a) :=
  mapM_inv (fun ⟨k, v⟩ d hd => by
    dsimp only at hd
    cases hv : (fromValue? v : Except String α) with
    | error e => rw [hv] at hd; cases hd
    | ok a =>
      rw [hv] at hd
      cases hd
      rw [LawfulValue.fromValue_exact a v hv]) h

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (Std.ExtTreeMap String α) where
  fromValue_toValue m :=
    ((codec_extTreeMap m).2 _).mpr ⟨_, (codec_extTreeMap m).1, by simpa using mapM_members_toValue m.toList⟩
  toValue_valid m := by
    rw [(codec_extTreeMap m).1, List.toArray_eq_iff.mpr rfl]
    simp only [Value.Valid, Value.isValid, Bool.and_eq_true]
    refine ⟨(keysIncrease_iff _).mpr ?_, membersValid_toValue m.toList⟩
    rw [List.map_map, List.pairwise_map]
    exact Std.ExtTreeMap.ordered_keys_toList.imp fun h => Std.compare_eq_lt.mp h
  fromValue_exact m w h := by
    obtain ⟨ms, rfl, hms⟩ := ((codec_extTreeMap m).2 w).mp h
    rw [(codec_extTreeMap m).1, ← mapM_members_exact hms]

private theorem lawful_of_text {α : Type u} [ToValue α] [FromValue α] {text : α → String}
    (h : ExactCodec fun a : α => Value.string (text a)) : LawfulValue α :=
  lawful_of_codec h fun _ => rfl

instance : LawfulValue LocalDate := lawful_of_text codec_localDate
instance : LawfulValue LocalTime := lawful_of_text codec_localTime
instance : LawfulValue LocalDateTime := lawful_of_text codec_localDateTime
instance : LawfulValue OffsetDateTime := lawful_of_text codec_offsetDateTime
instance : LawfulValue DateTime := lawful_of_text codec_dateTime

end ExactJSON
