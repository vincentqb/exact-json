module

public import ExactJSON.CodecLaws
public import ExactJSON.DateTimeLaws
public import ExactJSON.FloatCodec

public section

namespace ExactJSON

universe u

theorem LawfulValue.exactCodec {α : Type u} [ToValue α] [FromValue α] [LawfulValue α]
    (h : ∀ w, FromValue.view (α := α) w = w) : ExactCodec (toValue : α → Value) :=
  fun a => ⟨rfl, fun w => by rw [LawfulValue.fromValue_iff, h], h⟩

/-- A lawful writer is one to one: its reader reads each value's text back as that value alone. -/
theorem LawfulValue.toValue_inj {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] {a b : α}
    (h : toValue a = toValue b) : a = b := by
  have := LawfulValue.fromValue_toValue (α := α) a
  rw [h, LawfulValue.fromValue_toValue] at this
  exact (Except.ok.inj this).symm

/-- Readers are forced by writers: two readers lawful for one writer read each value that both accept as the same
thing, since each finds in it the greatest part that the writer writes. -/
theorem LawfulValue.agree {α : Type u} [ToValue α] (r₁ r₂ : FromValue α) [@LawfulValue α _ r₁]
    [@LawfulValue α _ r₂] {w : Value} {a b : α} (ha : r₁.fromValue? w = .ok a) (hb : r₂.fromValue? w = .ok b) :
    a = b := by
  have va := (@LawfulValue.fromValue_iff α _ r₁ _ a w).mp ha
  have vb := (@LawfulValue.fromValue_iff α _ r₂ _ b w).mp hb
  have pa : (toValue a).Part w := va ▸ @LawfulValue.view_part α _ r₁ _ w
  have pb : (toValue b).Part w := vb ▸ @LawfulValue.view_part α _ r₂ _ w
  have hab : (toValue a).Part (toValue b) := vb ▸ @LawfulValue.view_max α _ r₂ _ a w pa
  have hba : (toValue b).Part (toValue a) := va ▸ @LawfulValue.view_max α _ r₁ _ b w pb
  exact @LawfulValue.toValue_inj α _ r₁ _ a b (Value.Part.antisymm hab hba)

private theorem lawful_of_codec {α : Type u} [ToValue α] [FromValue α] {f : α → Value}
    (h : ExactCodec f) (hv : ∀ a, (f a).Valid) (hview : ∀ w, FromValue.view (α := α) w = w) : LawfulValue α where
  fromValue_iff a w := by rw [hview, (h a).1]; exact (h a).2.1 w
  view_toValue _ := hview _
  view_part w := by rw [hview]; exact Value.Part.refl w
  view_max _ w hw := by rw [hview]; exact hw
  toValue_valid a := (h a).1 ▸ hv a

instance : LawfulValue String := lawful_of_codec codec_string (fun _ => rfl) fun _ => rfl
instance : LawfulValue Bool := lawful_of_codec codec_bool (fun _ => rfl) fun _ => rfl
instance : LawfulValue Int := lawful_of_codec codec_int (fun _ => rfl) fun _ => rfl
instance : LawfulValue Nat := lawful_of_codec codec_nat (fun _ => rfl) fun _ => rfl
instance : LawfulValue UInt8 := lawful_of_codec codec_uInt8 (fun _ => rfl) fun _ => rfl
instance : LawfulValue UInt16 := lawful_of_codec codec_uInt16 (fun _ => rfl) fun _ => rfl
instance : LawfulValue UInt32 := lawful_of_codec codec_uInt32 (fun _ => rfl) fun _ => rfl
instance : LawfulValue UInt64 := lawful_of_codec codec_uInt64 (fun _ => rfl) fun _ => rfl
instance : LawfulValue Int8 := lawful_of_codec codec_int8 (fun _ => rfl) fun _ => rfl
instance : LawfulValue Int16 := lawful_of_codec codec_int16 (fun _ => rfl) fun _ => rfl
instance : LawfulValue Int32 := lawful_of_codec codec_int32 (fun _ => rfl) fun _ => rfl
instance : LawfulValue Int64 := lawful_of_codec codec_int64 (fun _ => rfl) fun _ => rfl
instance : LawfulValue Char := lawful_of_codec codec_char (fun _ => rfl) fun _ => rfl
instance : LawfulValue Decimal := lawful_of_codec codec_decimal (fun _ => rfl) fun _ => rfl

instance : LawfulValue FiniteFloat where
  fromValue_iff x w := (codec_finiteFloat x).2.1 w
  view_toValue _ := rfl
  view_part w := Value.Part.refl w
  view_max _ _ h := h
  toValue_valid x := by
    obtain ⟨d, hd, -⟩ := (codec_finiteFloat x).1
    rw [hd]
    rfl

private theorem mapM_iff {γ : Type u} {δ : Type} {read : δ → Except String γ} {see : δ → δ} {enc : γ → δ}
    (h : ∀ a w, read w = .ok a ↔ see w = enc a) :
    ∀ (vs : List δ) (xs : List γ), vs.mapM read = .ok xs ↔ vs.map see = xs.map enc
  | [], xs => by
    cases xs with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons x xs => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | v :: vs, xs => by
    rw [List.mapM_cons]
    cases hv : read v with
    | error e =>
      refine ⟨fun h => (by cases h), fun he => ?_⟩
      cases xs with
      | nil => cases he
      | cons x xs =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at he
        rw [(h x v).mpr he.1] at hv
        cases hv
    | ok a =>
      cases hvs : vs.mapM read with
      | error e =>
        refine ⟨fun h => by simp [bind, Except.bind] at h, fun he => ?_⟩
        cases xs with
        | nil => cases he
        | cons x xs =>
          rw [List.map_cons, List.map_cons, List.cons.injEq] at he
          rw [(mapM_iff h vs xs).mpr he.2] at hvs
          cases hvs
      | ok as =>
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        constructor
        · rintro rfl
          rw [List.map_cons, List.map_cons, (h a v).mp hv, (mapM_iff h vs as).mp hvs]
        · intro he
          cases xs with
          | nil => cases he
          | cons x xs =>
            rw [List.map_cons, List.map_cons, List.cons.injEq] at he
            have hx := (h x v).mpr he.1
            rw [hv] at hx
            cases hx
            have := (mapM_iff h vs xs).mpr he.2
            rw [hvs] at this
            cases this
            rfl

private theorem itemsPart_map {f : Value → Value} (h : ∀ u, (f u).Part u) :
    ∀ xs : List Value, ItemsPart (xs.map f) xs
  | [] => .nil
  | x :: xs => .cons (h x) (itemsPart_map h xs)

private theorem itemsPart_view {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ {xs : List α} {ys : List Value}, ItemsPart (xs.map toValue) ys →
      ItemsPart (xs.map toValue) (ys.map (FromValue.view (α := α)))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons (LawfulValue.view_max _ _ h) (itemsPart_view t)

private theorem membersPart_view {α : Type u} [ToValue α] [FromValue α] [LawfulValue α]
    {g : String × Value → String × Value} (hg : ∀ k v, g (k, v) = (k, FromValue.view (α := α) v)) :
    ∀ {ms ns : List (String × Value)}, (∀ p ∈ ms, ∃ a : α, p.2 = toValue a) → MembersPart ms ns →
      MembersPart ms (ns.map g)
  | [], [], _, .nil => .nil
  | _, _ :: _, he, .drop t => .drop (membersPart_view hg he t)
  | (k, _) :: _, (_, v) :: _, he, .keep h t => by
    rw [List.map_cons, hg]
    obtain ⟨a, ha⟩ := he _ List.mem_cons_self
    simp only at ha
    subst ha
    exact .keep (LawfulValue.view_max a v h) (membersPart_view hg (fun p hp => he p (List.mem_cons_of_mem _ hp)) t)

private theorem array_view_max {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (xs : List α) (w : Value)
    (h : (Value.array ⟨xs.map toValue⟩).Part w) :
    (Value.array ⟨xs.map toValue⟩).Part (FromValue.view (α := Array α) w) := by
  cases w with
  | array items =>
    obtain ⟨zs⟩ := items
    cases h with
    | array hp =>
      show Value.Part _ (.array (Array.map (FromValue.view (α := α)) ⟨zs⟩))
      rw [show Array.map (FromValue.view (α := α)) ⟨zs⟩ = ⟨zs.map (FromValue.view (α := α))⟩ from Array.ext' (by simp)]
      exact .array (itemsPart_view hp)
  | _ => cases h

private theorem membersPart_map {g : String × Value → String × Value} (h : ∀ k v, (g (k, v)).1 = k ∧ (g (k, v)).2.Part v) :
    ∀ ms : List (String × Value), MembersPart (ms.map g) ms
  | [] => .nil
  | (k, v) :: ms => by
    rw [List.map_cons, show g (k, v) = (k, (g (k, v)).2) from Prod.ext (h k v).1 rfl]
    exact .keep (h k v).2 (membersPart_map h ms)

private theorem itemsValid_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (xs : List α), itemsValid (xs.map toValue) = true
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, itemsValid, LawfulValue.toValue_valid x, itemsValid_toValue xs, Bool.and_self]

private theorem map_view_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (xs : List α) :
    (xs.map toValue).map (FromValue.view (α := α)) = xs.map toValue := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => LawfulValue.view_toValue x

private theorem array_view_iff {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (w : Value) (xs : List α) :
    (∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM fromValue? = .ok xs) ↔
      FromValue.view (α := Array α) w = .array (xs.map toValue).toArray := by
  constructor
  · rintro ⟨vs, rfl, hvs⟩
    show Value.array (vs.map (FromValue.view (α := α))) = _
    congr 1
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, (mapM_iff LawfulValue.fromValue_iff vs.toList xs).mp hvs]
  · intro h
    cases w with
    | array vs =>
      refine ⟨vs, rfl, (mapM_iff LawfulValue.fromValue_iff vs.toList xs).mpr ?_⟩
      have h' : Value.array (vs.map (FromValue.view (α := α))) = .array (xs.map toValue).toArray := h
      rw [Value.array.injEq] at h'
      rw [← Array.toList_map, h', List.toList_toArray]
    | _ => cases h

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (Array α) where
  fromValue_iff xs w := by
    rw [(codec_array xs).2.1 w, (codec_array xs).1]
    have := array_view_iff (α := α) w xs.toList
    rwa [← Array.toList_map, Array.toArray_toList] at this
  view_toValue xs := by
    rw [(codec_array xs).1]
    show Value.array ((xs.map toValue).map (FromValue.view (α := α))) = _
    rw [Array.map_map]
    congr 1
    exact Array.map_congr_left fun x _ => LawfulValue.view_toValue x
  view_part w := by
    cases w with
    | array items =>
      obtain ⟨xs⟩ := items
      show Value.Part (.array (Array.map (FromValue.view (α := α)) ⟨xs⟩)) (.array ⟨xs⟩)
      rw [show Array.map (FromValue.view (α := α)) ⟨xs⟩ = ⟨xs.map (FromValue.view (α := α))⟩ from Array.ext' (by simp)]
      exact .array (itemsPart_map LawfulValue.view_part xs)
    | _ => exact Value.Part.refl _
  view_max xs w h := by
    rw [(codec_array xs).1, show xs.map toValue = ⟨xs.toList.map toValue⟩ from Array.ext' (by simp)] at h ⊢
    exact array_view_max xs.toList w h
  toValue_valid xs := by
    rw [(codec_array xs).1]
    simpa [Value.Valid, Value.isValid] using itemsValid_toValue xs.toList

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (List α) where
  fromValue_iff xs w := by
    rw [(codec_list xs).2.1 w, (codec_list xs).1]
    exact array_view_iff w xs
  view_toValue xs := by
    rw [(codec_list xs).1]
    show Value.array ((xs.map toValue).toArray.map (FromValue.view (α := α))) = _
    rw [List.map_toArray, map_view_toValue]
  view_part w := LawfulValue.view_part (α := Array α) w
  view_max xs w h := by
    rw [(codec_list xs).1, show (xs.map toValue).toArray = ⟨xs.map toValue⟩ from Array.ext' (by simp)] at h ⊢
    exact array_view_max xs w h
  toValue_valid xs := by
    rw [(codec_list xs).1]
    simpa [Value.Valid, Value.isValid] using itemsValid_toValue xs

instance {α β : Type u} [ToValue α] [FromValue α] [LawfulValue α] [ToValue β] [FromValue β] [LawfulValue β] :
    LawfulValue (α × β) where
  fromValue_iff p w := by
    rw [(codec_prod p.1 p.2).2.1 w, (codec_prod p.1 p.2).1]
    constructor
    · rintro ⟨va, vb, rfl, ha, hb⟩
      show Value.array #[FromValue.view (α := α) va, FromValue.view (α := β) vb] = _
      rw [LawfulValue.fromValue_exact p.1 va ha, LawfulValue.fromValue_exact p.2 vb hb]
    · intro h
      match w, h with
      | .array ⟨[va, vb]⟩, h =>
        have h' : Value.array #[FromValue.view (α := α) va, FromValue.view (α := β) vb] =
          .array #[toValue p.1, toValue p.2] := h
        obtain ⟨h1, h2⟩ : FromValue.view (α := α) va = toValue p.1 ∧ FromValue.view (α := β) vb = toValue p.2 := by
          simpa using h'
        exact ⟨va, vb, rfl, (LawfulValue.fromValue_iff p.1 va).mpr h1, (LawfulValue.fromValue_iff p.2 vb).mpr h2⟩
      | .array ⟨[]⟩, h => cases h
      | .array ⟨[_]⟩, h => cases h
      | .array ⟨_ :: _ :: _ :: _⟩, h => cases h
      | .null, h | .string _, h | .integer _, h | .decimal _, h | .boolean _, h | .table _, h => cases h
  view_toValue p := by
    rw [(codec_prod p.1 p.2).1]
    show Value.array #[FromValue.view (α := α) (toValue p.1), FromValue.view (α := β) (toValue p.2)] = _
    rw [LawfulValue.view_toValue, LawfulValue.view_toValue]
  view_part w := by
    match w with
    | .array ⟨[a, b]⟩ =>
      show Value.Part (.array #[FromValue.view (α := α) a, FromValue.view (α := β) b]) (.array ⟨[a, b]⟩)
      exact .array (.cons (LawfulValue.view_part a) (.cons (LawfulValue.view_part b) .nil))
    | .array ⟨[]⟩ | .array ⟨[_]⟩ | .array ⟨_ :: _ :: _ :: _⟩ | .null | .string _ | .integer _ | .decimal _
    | .boolean _ | .table _ => exact Value.Part.refl _
  view_max p w h := by
    rw [(codec_prod p.1 p.2).1] at h ⊢
    match w, h with
    | .array ⟨[a, b]⟩, .array (.cons ha (.cons hb .nil)) =>
      show Value.Part _ (.array #[FromValue.view (α := α) a, FromValue.view (α := β) b])
      exact .array (.cons (LawfulValue.view_max p.1 a ha) (.cons (LawfulValue.view_max p.2 b hb) .nil))
  toValue_valid p := by
    rw [(codec_prod p.1 p.2).1]
    simp [Value.Valid, Value.isValid, itemsValid, LawfulValue.toValue_valid p.1, LawfulValue.toValue_valid p.2]

instance {α : Type u} [ToValue α] [FromValue α] [NotNull α] [LawfulValue α] : LawfulValue (Option α) where
  fromValue_iff o w := by
    rw [(codec_option o).2.1 w]
    cases o with
    | none =>
      show w = .null ↔ FromValue.view (α := α) w = .null
      exact (LawfulValue.view_part w).null_iff.symm
    | some a =>
      show (w ≠ .null ∧ fromValue? w = .ok a) ↔ FromValue.view (α := α) w = toValue a
      rw [LawfulValue.fromValue_iff]
      refine ⟨fun h => h.2, fun h => ⟨fun hw => ?_, h⟩⟩
      exact NotNull.toValue_ne_null a (h.symm.trans ((LawfulValue.view_part w).null_iff.mpr hw))
  view_toValue o := by
    cases o with
    | none => exact (LawfulValue.view_part (α := α) .null).null_iff.mpr rfl
    | some a => exact LawfulValue.view_toValue a
  view_part w := LawfulValue.view_part (α := α) w
  view_max o w h := by
    cases o with
    | none =>
      have hn : toValue (none : Option α) = .null := (codec_option (none : Option α)).1
      rw [hn] at h ⊢
      cases h
      show Value.null.Part (FromValue.view (α := α) .null)
      rw [(LawfulValue.view_part (α := α) .null).null_iff.mpr rfl]
      exact .null
    | some a =>
      have hs : toValue (some a) = toValue a := (codec_option (some a)).1
      rw [hs] at h ⊢
      exact LawfulValue.view_max a w h
  toValue_valid o := by
    rw [(codec_option o).1]
    cases o with
    | none => rfl
    | some a => exact LawfulValue.toValue_valid a

private theorem membersValid_toValue {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] :
    ∀ (l : List (String × α)), membersValid (l.map fun (k, a) => (k, toValue a)) = true
  | [] => rfl
  | (k, a) :: l => by
    simp only [List.map_cons, membersValid, LawfulValue.toValue_valid a, membersValid_toValue l, Bool.and_self]

private theorem member_lawful {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] (p : String × α)
    (m : String × Value) :
    ((m.1, ·) <$> fromValue? m.2 : Except String (String × α)) = .ok p ↔
      (m.1, FromValue.view (α := α) m.2) = (p.1, toValue p.2) := by
  obtain ⟨k, a⟩ := p
  obtain ⟨k', v⟩ := m
  cases hv : (fromValue? v : Except String α) with
  | error e =>
    simp only [Functor.map, Except.map]
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp only [Prod.mk.injEq] at h
    rw [(LawfulValue.fromValue_iff a v).mpr h.2] at hv
    cases hv
  | ok b =>
    simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq]
    rw [← LawfulValue.fromValue_iff a v, hv, Except.ok.injEq]

instance {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] : LawfulValue (Std.ExtTreeMap String α) where
  fromValue_iff m w := by
    rw [(codec_extTreeMap m).2.1 w, (codec_extTreeMap m).1]
    have hm := mapM_iff (member_lawful (α := α))
    constructor
    · rintro ⟨ms, rfl, hms⟩
      show Value.table (ms.map fun (k, v) => (k, FromValue.view (α := α) v)) = _
      congr 1
      apply Array.toList_inj.mp
      rw [Array.toList_map, List.toList_toArray]
      exact (hm ms.toList m.toList).mp hms
    · intro h
      cases w with
      | table ms =>
        refine ⟨ms, rfl, (hm ms.toList m.toList).mpr ?_⟩
        have h' : Value.table (ms.map fun (k, v) => (k, FromValue.view (α := α) v)) =
          .table (m.toList.map fun (k, a) => (k, toValue a)).toArray := h
        rw [Value.table.injEq] at h'
        rw [← Array.toList_map, h', List.toList_toArray]
      | _ => cases h
  view_toValue m := by
    rw [(codec_extTreeMap m).1]
    show Value.table ((m.toList.map fun (k, a) => (k, toValue a)).toArray.map
      fun (k, v) => (k, FromValue.view (α := α) v)) = _
    rw [List.map_toArray, List.map_map]
    congr 2
    exact List.map_congr_left fun ⟨k, a⟩ _ => by simp [LawfulValue.view_toValue a]
  view_part w := by
    cases w with
    | table members =>
      obtain ⟨ms⟩ := members
      show Value.Part (.table (Array.map (fun (k, v) => (k, FromValue.view (α := α) v)) ⟨ms⟩)) (.table ⟨ms⟩)
      have hm : ∀ g : String × Value → String × Value, Array.map g ⟨ms⟩ = ⟨ms.map g⟩ := fun g => Array.ext' (by simp)
      rw [hm]
      exact .table (membersPart_map (fun _ v => ⟨rfl, LawfulValue.view_part v⟩) ms)
    | _ => exact Value.Part.refl _
  view_max m w h := by
    have ht : ∀ l : List (String × Value), l.toArray = ⟨l⟩ := fun l => Array.ext' (by simp)
    rw [(codec_extTreeMap m).1, ht] at h ⊢
    have he : ∀ p ∈ m.toList.map (fun (k, a) => (k, toValue a)), ∃ a : α, p.2 = toValue a := fun p hp => by
      obtain ⟨⟨k, a⟩, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨a, rfl⟩
    cases w with
    | table members =>
      obtain ⟨ns⟩ := members
      cases h with
      | table hp =>
        show Value.Part _ (.table (Array.map (fun (k, v) => (k, FromValue.view (α := α) v)) ⟨ns⟩))
        have hm : ∀ g : String × Value → String × Value, Array.map g ⟨ns⟩ = ⟨ns.map g⟩ := fun g => Array.ext' (by simp)
        rw [hm]
        exact .table (membersPart_view (fun _ _ => rfl) he hp)
    | _ => cases h
  toValue_valid m := by
    rw [(codec_extTreeMap m).1, List.toArray_eq_iff.mpr rfl]
    simp only [Value.Valid, Value.isValid, Bool.and_eq_true]
    refine ⟨(keysIncrease_iff _).mpr ?_, membersValid_toValue m.toList⟩
    rw [List.map_map, List.pairwise_map]
    exact Std.ExtTreeMap.ordered_keys_toList.imp fun h => Std.compare_eq_lt.mp h

private theorem lawful_of_text {α : Type u} [ToValue α] [FromValue α] {text : α → String}
    (h : ExactCodec fun a : α => Value.string (text a)) (hview : ∀ w, FromValue.view (α := α) w = w) : LawfulValue α :=
  lawful_of_codec h (fun _ => rfl) hview

instance : LawfulValue LocalDate := lawful_of_text codec_localDate fun _ => rfl
instance : LawfulValue LocalTime := lawful_of_text codec_localTime fun _ => rfl
instance : LawfulValue LocalDateTime := lawful_of_text codec_localDateTime fun _ => rfl
instance : LawfulValue OffsetDateTime := lawful_of_text codec_offsetDateTime fun _ => rfl
instance : LawfulValue DateTime := lawful_of_text codec_dateTime fun _ => rfl

end ExactJSON
