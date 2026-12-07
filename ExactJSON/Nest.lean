module

public import ExactJSON.CodecLaws

@[expose] public section

namespace ExactJSON.Derive

universe u

abbrev Lawful {α : Type u} (read : Value → Except String α) (see : Value → Value) (enc : α → Value) : Prop :=
  ∀ a w, read w = .ok a ↔ see w = enc a

def Keeps (see : Value → Value) : Prop := ∀ w, see w = .null ↔ w = .null

theorem keeps_keepWith (views : List (String × (Value → Value))) : Keeps (Value.keepWith views) := by
  intro w
  cases w with
  | table ms => obtain ⟨ms⟩ := ms; exact ⟨nofun, nofun⟩
  | _ => exact Iff.rfl

section

variable {β γ : Type u}

def arrRead (f : Value → Except String β) : Value → Except String (Array β) :=
  @fromValue? (Array β) (@instFromValueArray β ⟨f, id⟩)

def listRead (f : Value → Except String β) : Value → Except String (List β) :=
  @fromValue? (List β) (@instFromValueList β ⟨f, id⟩)

def optRead (f : Value → Except String β) : Value → Except String (Option β)
  | .null => .ok none
  | v => some <$> f v

def prodRead (f : Value → Except String β) (g : Value → Except String γ) : Value → Except String (β × γ) :=
  @fromValue? (β × γ) (@instFromValueProd β γ ⟨f, id⟩ ⟨g, id⟩)

def arrView (g : Value → Value) : Value → Value
  | .array items => .array (items.map g)
  | v => v

def prodView (g₁ g₂ : Value → Value) : Value → Value
  | .array #[a, b] => .array #[g₁ a, g₂ b]
  | v => v

def arrEnc (e : β → Value) (xs : Array β) : Value := .array (xs.map e)

def listEnc (e : β → Value) (xs : List β) : Value := arrEnc e xs.toArray

def optEnc (e : β → Value) : Option β → Value
  | none => .null
  | some a => e a

def prodEnc (e₁ : β → Value) (e₂ : γ → Value) (p : β × γ) : Value := .array #[e₁ p.1, e₂ p.2]

def arrEncW [SizeOf β] (xs : Array β) (f : (y : β) → sizeOf y < sizeOf xs → Value) : Value :=
  .array (xs.attach.map fun ⟨y, h⟩ => f y (Array.sizeOf_lt_of_mem h))

def listEncW [SizeOf β] (xs : List β) (f : (y : β) → sizeOf y < sizeOf xs → Value) : Value :=
  .array (xs.attach.map fun ⟨y, h⟩ => f y (List.sizeOf_lt_of_mem h)).toArray

def optEncW [SizeOf β] : (o : Option β) → ((y : β) → sizeOf y < sizeOf o → Value) → Value
  | none, _ => .null
  | some y, f => f y (by simp)

def optEntryW [SizeOf β] : (o : Option β) → ((y : β) → sizeOf y < sizeOf o → Value) → Option Value
  | none, _ => none
  | some y, f => some (f y (by simp))

def prodEncW [SizeOf β] [SizeOf γ] :
    (p : β × γ) → ((y : β) → sizeOf y < sizeOf p → Value) → ((z : γ) → sizeOf z < sizeOf p → Value) → Value
  | (a, b), f, g => .array #[f a (by simp only [Prod.mk.sizeOf_spec]; omega), g b (by simp only [Prod.mk.sizeOf_spec]; omega)]

theorem arrEncW_eq [SizeOf β] (xs : Array β) (e : β → Value) : arrEncW xs (fun y _ => e y) = arrEnc e xs := by
  simp [arrEncW, arrEnc]

theorem listEncW_eq [SizeOf β] (xs : List β) (e : β → Value) : listEncW xs (fun y _ => e y) = listEnc e xs := by
  simp [listEncW, listEnc, arrEnc]

theorem optEncW_eq [SizeOf β] (o : Option β) (e : β → Value) : optEncW o (fun y _ => e y) = optEnc e o := by
  cases o <;> rfl

theorem optEntryW_eq [SizeOf β] (o : Option β) (e : β → Value) : optEntryW o (fun y _ => e y) = o.map e := by
  cases o <;> rfl

theorem prodEncW_eq [SizeOf β] [SizeOf γ] (p : β × γ) (e₁ : β → Value) (e₂ : γ → Value) :
    prodEncW p (fun y _ => e₁ y) (fun z _ => e₂ z) = prodEnc e₁ e₂ p := by
  obtain ⟨a, b⟩ := p
  rfl

private theorem mapM_iff {δ : Type u} {read : Value → Except String δ} {see : Value → Value} {enc : δ → Value}
    (h : Lawful read see enc) :
    ∀ (vs : List Value) (xs : List δ), vs.mapM read = .ok xs ↔ vs.map see = xs.map enc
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

private theorem items_iff {read : Value → Except String β} {see : Value → Value} {enc : β → Value}
    (h : Lawful read see enc) (w : Value) (xs : List β) :
    (∃ vs : Array Value, w = .array vs ∧ vs.toList.mapM read = .ok xs) ↔
      arrView see w = .array (xs.map enc).toArray := by
  constructor
  · rintro ⟨vs, rfl, hvs⟩
    show Value.array (vs.map see) = _
    congr 1
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, (mapM_iff h vs.toList xs).mp hvs]
  · intro hw
    cases w with
    | array vs =>
      refine ⟨vs, rfl, (mapM_iff h vs.toList xs).mpr ?_⟩
      have h' : Value.array (vs.map see) = .array (xs.map enc).toArray := hw
      rw [Value.array.injEq] at h'
      rw [← Array.toList_map, h', List.toList_toArray]
    | _ => cases hw

theorem lawful_arr {f : Value → Except String β} {g : Value → Value} {e : β → Value} (h : Lawful f g e) :
    Lawful (arrRead f) (arrView g) (arrEnc e) := by
  intro xs w
  have hr := (@codec_array β ⟨e⟩ ⟨f, id⟩ xs).2.1 w
  rw [show arrRead f w = @fromValue? (Array β) (@instFromValueArray β ⟨f, id⟩) w from rfl, hr]
  have := items_iff h w xs.toList
  rwa [← Array.toList_map, Array.toArray_toList] at this

theorem lawful_list {f : Value → Except String β} {g : Value → Value} {e : β → Value} (h : Lawful f g e) :
    Lawful (listRead f) (arrView g) (listEnc e) := by
  intro xs w
  have hr := (@codec_list β ⟨e⟩ ⟨f, id⟩ xs).2.1 w
  rw [show listRead f w = @fromValue? (List β) (@instFromValueList β ⟨f, id⟩) w from rfl, hr]
  rw [show listEnc e xs = .array (xs.map e).toArray from by simp [listEnc, arrEnc]]
  exact items_iff h w xs

private theorem optRead_ne_null {f : Value → Except String β} {v : Value} (hv : v ≠ .null) :
    optRead f v = some <$> f v := by
  cases v with
  | null => exact absurd rfl hv
  | _ => rfl

theorem lawful_opt {f : Value → Except String β} {g : Value → Value} {e : β → Value} (h : Lawful f g e)
    (hk : Keeps g) (hn : ∀ a, e a ≠ .null) : Lawful (optRead f) g (optEnc e) := by
  intro o w
  cases o with
  | none =>
    show optRead f w = .ok none ↔ g w = .null
    rw [hk w]
    by_cases hw : w = .null
    · subst hw
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [optRead_ne_null hw]
      refine ⟨fun h' => ?_, fun h' => absurd h' hw⟩
      cases hf : f w <;> rw [hf] at h' <;> cases h'
  | some a =>
    show optRead f w = .ok (some a) ↔ g w = e a
    by_cases hw : w = .null
    · subst hw
      exact ⟨fun h' => (by cases h'), fun h' => absurd (h'.symm.trans ((hk .null).mpr rfl)) (hn a)⟩
    · rw [optRead_ne_null hw, ← h a w]
      cases f w <;> simp [Functor.map, Except.map]

theorem lawful_prod {f₁ : Value → Except String β} {g₁ : Value → Value} {e₁ : β → Value}
    {f₂ : Value → Except String γ} {g₂ : Value → Value} {e₂ : γ → Value}
    (h₁ : Lawful f₁ g₁ e₁) (h₂ : Lawful f₂ g₂ e₂) : Lawful (prodRead f₁ f₂) (prodView g₁ g₂) (prodEnc e₁ e₂) := by
  intro p w
  obtain ⟨a, b⟩ := p
  have hr := (@codec_prod β γ ⟨e₁⟩ ⟨e₂⟩ ⟨f₁, id⟩ ⟨f₂, id⟩ a b).2.1 w
  rw [show prodRead f₁ f₂ w = @fromValue? (β × γ) (@instFromValueProd β γ ⟨f₁, id⟩ ⟨f₂, id⟩) w from rfl, hr]
  constructor
  · rintro ⟨va, vb, rfl, ha, hb⟩
    show Value.array #[g₁ va, g₂ vb] = _
    rw [(h₁ a va).mp ha, (h₂ b vb).mp hb]
    rfl
  · intro hw
    match w, hw with
    | .array ⟨[va, vb]⟩, hw =>
      have h' : Value.array #[g₁ va, g₂ vb] = .array #[e₁ a, e₂ b] := hw
      obtain ⟨ha, hb⟩ : g₁ va = e₁ a ∧ g₂ vb = e₂ b := by simpa using h'
      exact ⟨va, vb, rfl, (h₁ a va).mpr ha, (h₂ b vb).mpr hb⟩
    | .array ⟨[]⟩, hw => cases hw
    | .array ⟨[_]⟩, hw => cases hw
    | .array ⟨_ :: _ :: _ :: _⟩, hw => cases hw
    | .null, hw | .string _, hw | .integer _, hw | .decimal _, hw | .boolean _, hw | .table _, hw => cases hw

theorem keeps_arrView (g : Value → Value) : Keeps (arrView g) := by
  intro w
  cases w with
  | array _ => exact ⟨nofun, nofun⟩
  | _ => exact Iff.rfl

theorem keeps_prodView (g₁ g₂ : Value → Value) : Keeps (prodView g₁ g₂) := by
  intro w
  match w with
  | .array ⟨[_, _]⟩ => exact ⟨nofun, nofun⟩
  | .array ⟨[]⟩ | .array ⟨[_]⟩ | .array ⟨_ :: _ :: _ :: _⟩ => exact ⟨nofun, nofun⟩
  | .null | .string _ | .integer _ | .decimal _ | .boolean _ | .table _ => exact Iff.rfl

theorem arrEnc_ne_null (e : β → Value) (xs : Array β) : arrEnc e xs ≠ .null := nofun

theorem listEnc_ne_null (e : β → Value) (xs : List β) : listEnc e xs ≠ .null := nofun

theorem prodEnc_ne_null (e₁ : β → Value) (e₂ : γ → Value) (p : β × γ) : prodEnc e₁ e₂ p ≠ .null := nofun

private theorem mapM_map_ok {f : Value → Except String β} {e : β → Value} :
    ∀ {xs : List β}, (∀ y ∈ xs, f (e y) = .ok y) → (xs.map e).mapM f = .ok xs
  | [], _ => rfl
  | y :: ys, h => by
    rw [List.map_cons, List.mapM_cons, h y List.mem_cons_self,
      mapM_map_ok fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

theorem arrRead_arrEnc {f : Value → Except String β} {e : β → Value} {xs : Array β}
    (h : ∀ y ∈ xs, f (e y) = .ok y) : arrRead f (arrEnc e xs) = .ok xs :=
  ((@codec_array β ⟨e⟩ ⟨f, id⟩ xs).2.1 _).mpr
    ⟨xs.map e, rfl, by rw [Array.toList_map]; exact mapM_map_ok fun y hy => h y (Array.mem_toList_iff.mp hy)⟩

theorem listRead_listEnc {f : Value → Except String β} {e : β → Value} {xs : List β}
    (h : ∀ y ∈ xs, f (e y) = .ok y) : listRead f (listEnc e xs) = .ok xs :=
  ((@codec_list β ⟨e⟩ ⟨f, id⟩ xs).2.1 _).mpr
    ⟨(xs.map e).toArray, by simp [listEnc, arrEnc], by rw [List.toList_toArray]; exact mapM_map_ok h⟩

theorem optRead_optEnc {f : Value → Except String β} {e : β → Value} {o : Option β}
    (h : ∀ y, o = some y → f (e y) = .ok y) (hn : ∀ a, e a ≠ .null) : optRead f (optEnc e o) = .ok o := by
  cases o with
  | none => rfl
  | some y =>
    show optRead f (e y) = .ok (some y)
    have hy := h y rfl
    cases hv : e y with
    | null => exact absurd hv (hn y)
    | _ => simp only [optRead, Functor.map, Except.map, ← hv, hy]

theorem prodRead_prodEnc {f₁ : Value → Except String β} {e₁ : β → Value} {f₂ : Value → Except String γ}
    {e₂ : γ → Value} {p : β × γ} (h₁ : f₁ (e₁ p.1) = .ok p.1) (h₂ : f₂ (e₂ p.2) = .ok p.2) :
    prodRead f₁ f₂ (prodEnc e₁ e₂ p) = .ok p := by
  obtain ⟨a, b⟩ := p
  exact ((@codec_prod β γ ⟨e₁⟩ ⟨e₂⟩ ⟨f₁, id⟩ ⟨f₂, id⟩ a b).2.1 _).mpr ⟨e₁ a, e₂ b, rfl, h₁, h₂⟩

private theorem itemsValid_map {e : β → Value} :
    ∀ {xs : List β}, (∀ y ∈ xs, (e y).Valid) → itemsValid (xs.map e) = true
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.map_cons, itemsValid, h y List.mem_cons_self,
      itemsValid_map fun z hz => h z (List.mem_cons_of_mem _ hz), Bool.and_self]

theorem valid_arrEnc {e : β → Value} {xs : Array β} (h : ∀ y ∈ xs, (e y).Valid) : (arrEnc e xs).Valid := by
  obtain ⟨l⟩ := xs
  rw [arrEnc, show Array.map e ⟨l⟩ = ⟨l.map e⟩ from Array.ext' (by simp)]
  exact itemsValid_map fun y hy => h y (Array.mem_def.mpr hy)

theorem valid_listEnc {e : β → Value} {xs : List β} (h : ∀ y ∈ xs, (e y).Valid) : (listEnc e xs).Valid :=
  valid_arrEnc fun y hy => h y (List.mem_toArray.mp hy)

theorem valid_optEnc {e : β → Value} {o : Option β} (h : ∀ y, o = some y → (e y).Valid) : (optEnc e o).Valid := by
  cases o with
  | none => rfl
  | some y => exact h y rfl

theorem valid_prodEnc {e₁ : β → Value} {e₂ : γ → Value} {p : β × γ} (h₁ : (e₁ p.1).Valid) (h₂ : (e₂ p.2).Valid) :
    (prodEnc e₁ e₂ p).Valid := by
  show itemsValid [e₁ p.1, e₂ p.2] = true
  simp only [itemsValid, h₁, h₂, Bool.and_self]

private theorem depth_le_itemsDepth {v : Value} : ∀ {xs : List Value}, v ∈ xs → v.depth ≤ itemsDepth xs
  | _ :: _, .head _ => by simp only [itemsDepth]; omega
  | _ :: _, .tail _ h => by have := depth_le_itemsDepth h; simp only [itemsDepth]; omega

theorem depth_arrEnc {e : β → Value} {xs : Array β} {y : β} (h : y ∈ xs) : (e y).depth ≤ (arrEnc e xs).depth := by
  obtain ⟨l⟩ := xs
  have := depth_le_itemsDepth (List.mem_map_of_mem (f := e) (show y ∈ l from Array.mem_def.mp h))
  rw [arrEnc, show Array.map e ⟨l⟩ = ⟨l.map e⟩ from Array.ext' (by simp)]
  show (e y).depth ≤ itemsDepth (l.map e) + 1
  omega

theorem depth_listEnc {e : β → Value} {xs : List β} {y : β} (h : y ∈ xs) : (e y).depth ≤ (listEnc e xs).depth :=
  depth_arrEnc (List.mem_toArray.mpr h)

theorem depth_optEnc {e : β → Value} {o : Option β} {y : β} (h : o = some y) : (e y).depth ≤ (optEnc e o).depth := by
  subst h
  exact Nat.le_refl _

theorem depth_prodEnc₁ {e₁ : β → Value} {e₂ : γ → Value} {p : β × γ} : (e₁ p.1).depth ≤ (prodEnc e₁ e₂ p).depth := by
  show (e₁ p.1).depth ≤ itemsDepth [e₁ p.1, e₂ p.2] + 1
  simp only [itemsDepth]
  omega

theorem depth_prodEnc₂ {e₁ : β → Value} {e₂ : γ → Value} {p : β × γ} : (e₂ p.2).depth ≤ (prodEnc e₁ e₂ p).depth := by
  show (e₂ p.2).depth ≤ itemsDepth [e₁ p.1, e₂ p.2] + 1
  simp only [itemsDepth]
  omega

end

private theorem itemsPart_map_below {g : Value → Value} {n : Nat} (h : ∀ u : Value, u.depth < n → (g u).Part u) :
    ∀ xs : List Value, (∀ x ∈ xs, x.depth < n) → ItemsPart (xs.map g) xs
  | [], _ => .nil
  | x :: xs, hx => .cons (h x (hx x List.mem_cons_self))
      (itemsPart_map_below h xs fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem depth_lt_array {x : Value} {xs : List Value} (hx : x ∈ xs) : x.depth < (Value.array ⟨xs⟩).depth := by
  have := depth_le_itemsDepth hx
  show x.depth < itemsDepth xs + 1
  omega

theorem parts_arr {g : Value → Value} {n : Nat} (h : ∀ u : Value, u.depth < n → (g u).Part u) :
    ∀ u : Value, u.depth < n → (arrView g u).Part u := by
  intro u hu
  cases u with
  | array items =>
    obtain ⟨xs⟩ := items
    show Value.Part (.array (Array.map g ⟨xs⟩)) (.array ⟨xs⟩)
    rw [show Array.map g ⟨xs⟩ = ⟨xs.map g⟩ from Array.ext' (by simp)]
    exact .array (itemsPart_map_below h xs fun x hx => Nat.lt_trans (depth_lt_array hx) hu)
  | _ => exact Value.Part.refl _

theorem parts_prod {g₁ g₂ : Value → Value} {n : Nat} (h₁ : ∀ u : Value, u.depth < n → (g₁ u).Part u)
    (h₂ : ∀ u : Value, u.depth < n → (g₂ u).Part u) : ∀ u : Value, u.depth < n → (prodView g₁ g₂ u).Part u := by
  intro u hu
  match u, hu with
  | .array ⟨[a, b]⟩, hu =>
    show Value.Part (.array #[g₁ a, g₂ b]) (.array ⟨[a, b]⟩)
    exact .array (.cons (h₁ a (Nat.lt_trans (depth_lt_array List.mem_cons_self) hu))
      (.cons (h₂ b (Nat.lt_trans (depth_lt_array (List.mem_cons_of_mem _ List.mem_cons_self)) hu)) .nil))
  | .array ⟨[]⟩, _ | .array ⟨[_]⟩, _ | .array ⟨_ :: _ :: _ :: _⟩, _ | .null, _ | .string _, _ | .integer _, _
  | .decimal _, _ | .boolean _, _ | .table _, _ => exact Value.Part.refl _

theorem agree_arr {g g' : Value → Value} {n : Nat} (h : ∀ u : Value, u.depth < n → g u = g' u) :
    ∀ u : Value, u.depth < n → arrView g u = arrView g' u := by
  intro u hu
  cases u with
  | array items =>
    obtain ⟨xs⟩ := items
    show Value.array (Array.map g ⟨xs⟩) = .array (Array.map g' ⟨xs⟩)
    congr 1
    exact Array.map_congr_left fun x hx => h x (Nat.lt_trans (depth_lt_array (Array.mem_def.mp hx)) hu)
  | _ => rfl

theorem agree_prod {g₁ g₁' g₂ g₂' : Value → Value} {n : Nat} (h₁ : ∀ u : Value, u.depth < n → g₁ u = g₁' u)
    (h₂ : ∀ u : Value, u.depth < n → g₂ u = g₂' u) :
    ∀ u : Value, u.depth < n → prodView g₁ g₂ u = prodView g₁' g₂' u := by
  intro u hu
  match u, hu with
  | .array ⟨[a, b]⟩, hu =>
    show Value.array #[g₁ a, g₂ b] = .array #[g₁' a, g₂' b]
    rw [h₁ a (Nat.lt_trans (depth_lt_array List.mem_cons_self) hu),
      h₂ b (Nat.lt_trans (depth_lt_array (List.mem_cons_of_mem _ List.mem_cons_self)) hu)]
  | .array ⟨[]⟩, _ | .array ⟨[_]⟩, _ | .array ⟨_ :: _ :: _ :: _⟩, _ | .null, _ | .string _, _ | .integer _, _
  | .decimal _, _ | .boolean _, _ | .table _, _ => rfl

end ExactJSON.Derive
