module

public import ExactJSONPatch.Read
public import ExactJSONPatch.PointerLaws
public import ExactJSONPatch.Lookup
public import ExactJSON.Lawful
public import ExactJSON.ShapesCodec
meta import ExactJSON.Kill

/-!
Reading an operation is lawful (`lawful_operation`). An operation is written as a table of its members
(`Operation.members`), and both the reader and the view are known by the members of a table at the operation's keys
(`Operation.keys`): a value reads as the operation exactly when it is a table that holds the operation's members at
those keys (`read_eq_ok_iff`), whatever else it holds, and its view is the operation's table exactly then
(`view_eq_toValue_iff`), as the view keeps the keys `op`, `path`, and the `from` or `value` that the `op` takes.
-/

public section

namespace ExactJSON

namespace Operation

/-- The name of the operation, as its `op` member writes it. -/
@[expose] def name : Operation → String
  | .add .. => "add"
  | .remove .. => "remove"
  | .replace .. => "replace"
  | .move .. => "move"
  | .copy .. => "copy"
  | .test .. => "test"

/-- The members that the operation is written as. -/
@[expose] def members : Operation → List (String × Value)
  | .add p x => [("op", .string "add"), ("path", .string p.text), ("value", x)]
  | .remove p => [("op", .string "remove"), ("path", .string p.text)]
  | .replace p x => [("op", .string "replace"), ("path", .string p.text), ("value", x)]
  | .move f p => [("from", .string f.text), ("op", .string "move"), ("path", .string p.text)]
  | .copy f p => [("from", .string f.text), ("op", .string "copy"), ("path", .string p.text)]
  | .test p x => [("op", .string "test"), ("path", .string p.text), ("value", x)]

/-- The keys of the members that the operation is written as. -/
@[expose] def keys (a : Operation) : List String := a.members.map (·.1)

theorem toValue_eq (a : Operation) : toValue a = Value.tableOf a.members := by
  cases a <;> rfl

/-- The keys that the view of a table keeps, by its `op` member. -/
@[expose] def viewKeys (op : Option Value) : List String :=
  ["op", "path"] ++ match op with
    | some (.string "add") | some (.string "replace") | some (.string "test") => ["value"]
    | some (.string "move") | some (.string "copy") => ["from"]
    | _ => []

theorem view_eq (w : Value) : view w = Value.keepWith ((viewKeys (w.get? "op")).map fun k => (k, id)) w := rfl

theorem lookup_op (a : Operation) : a.members.lookup "op" = some (.string a.name) := by
  cases a <;> simp [members, name, lookup_cons]

theorem mem_viewKeys (a : Operation) (k : String) : k ∈ viewKeys (some (.string a.name)) ↔ k ∈ a.keys := by
  cases a <;> simp [viewKeys, keys, members, name]
  all_goals constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

theorem op_mem_keys (a : Operation) : "op" ∈ a.keys := by
  cases a <;> simp [keys, members]

theorem lookup_eq_none_of_not_mem {a : Operation} {k : String} (h : k ∉ a.keys) : a.members.lookup k = none :=
  lookup_eq_none_of fun _ hm hk => h (hk ▸ List.mem_map_of_mem hm)

theorem get?_toValue (a : Operation) (k : String) : (toValue a).get? k = a.members.lookup k := by
  rw [toValue_eq, get?_tableOf]

/-- Two values are the same table when both are tables with the same lookups. -/
theorem eq_of_get? {v w : Value} (hv : ∃ ms, v = .table ms) (hw : ∃ ns, w = .table ns)
    (h : ∀ k, v.get? k = w.get? k) : v = w := by
  obtain ⟨ms, rfl⟩ := hv
  obtain ⟨ns, rfl⟩ := hw
  exact table_eq_iff.mpr h

theorem toValue_table (a : Operation) : ∃ ms, toValue a = .table ms := ⟨_, toValue_eq a⟩

/-- A table holds the operation's members at the operation's keys. -/
@[expose] def Holds (a : Operation) (w : Value) : Prop :=
  ∃ ms, w = .table ms ∧ ∀ k ∈ a.keys, ms.toList.lookup k = a.members.lookup k

theorem view_eq_toValue_iff (a : Operation) (w : Value) : view w = toValue a ↔ a.Holds w := by
  constructor
  · intro h
    cases w with
    | table ms =>
      refine ⟨ms, rfl, fun k hk => ?_⟩
      have hg := fun k => congrArg (Value.get? · k) h
      simp only [view_eq, get?_keepWith, get?_toValue] at hg
      have hop : ms.toList.lookup "op" = some (.string a.name) := by
        have := hg "op"
        simp only [viewKeys, List.cons_append, List.mem_cons, true_or, ite_true] at this
        rw [this, lookup_op]
      have := hg k
      rw [show (Value.table ms).get? "op" = ms.toList.lookup "op" from rfl, hop,
        ite_eq_left ((mem_viewKeys a k).mpr hk)] at this
      exact this
    | null | string _ | integer _ | decimal _ | boolean _ | array _ =>
      obtain ⟨ms, hms⟩ := toValue_table a
      rw [hms] at h
      cases h
  · rintro ⟨ms, rfl, h⟩
    have hop : ms.toList.lookup "op" = some (.string a.name) := (h "op" (op_mem_keys a)).trans (lookup_op a)
    refine eq_of_get? ⟨_, rfl⟩ (toValue_table a) fun k => ?_
    rw [view_eq, get?_keepWith, get?_toValue, show (Value.table ms).get? "op" = ms.toList.lookup "op" from rfl, hop]
    by_cases hk : k ∈ a.keys
    · rw [ite_eq_left ((mem_viewKeys a k).mpr hk), h k hk]
    · rw [ite_eq_right (fun h' => hk ((mem_viewKeys a k).mp h')), lookup_eq_none_of_not_mem hk]

theorem pointerAt_eq_ok_iff (w : Value) (key : String) (p : Pointer) :
    pointerAt w key = .ok p ↔ w.get? key = some (.string p.text) := by
  unfold pointerAt
  constructor
  · intro h
    split at h
    · rename_i s hs
      split at h
      · rename_i q hq
        cases h
        rw [hs, Pointer.text_of_parse hq]
      · cases h
    · simp [withContext, typeMismatch, Except.mapError] at h
    · cases h
  · intro h
    rw [h]
    simp only [Pointer.parse_text]

theorem valueAt_eq_ok_iff (w : Value) (key : String) (x : Value) : valueAt w key = .ok x ↔ w.get? key = some x := by
  unfold valueAt
  constructor
  · intro h
    split at h
    · rename_i v hv
      cases h
      exact hv
    · cases h
  · intro h
    rw [h]

private theorem bind_eq_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

theorem read_eq_ok_iff (a : Operation) (w : Value) : Operation.read w = .ok a ↔ a.Holds w := by
  constructor
  · intro h
    cases w with
    | table ms =>
      refine ⟨ms, rfl, ?_⟩
      simp only [Operation.read] at h
      split at h
      all_goals first
        | (rename_i hop
           simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq, pointerAt_eq_ok_iff, valueAt_eq_ok_iff] at h
           obtain ⟨p, hp, q, hq, rfl⟩ := h
           intro k hk
           simp only [keys, members, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
           rcases hk with rfl | rfl | rfl <;> simp_all [members, lookup_cons, Value.get?])
        | (rename_i hop
           simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq, pointerAt_eq_ok_iff] at h
           obtain ⟨p, hp, rfl⟩ := h
           intro k hk
           simp only [keys, members, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
           rcases hk with rfl | rfl <;> simp_all [members, lookup_cons, Value.get?])
        | (simp [withContext, typeMismatch, Except.mapError] at h
           split at h <;> cases h)
        | cases h
    | null | string _ | integer _ | decimal _ | boolean _ | array _ =>
      simp [Operation.read, typeMismatch] at h
  · rintro ⟨ms, rfl, h⟩
    have hop := (h "op" (op_mem_keys a)).trans (lookup_op a)
    cases a with
    | add p x =>
      have hp := h "path" (by simp [keys, members])
      have hx := h "value" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp hx
      simp [Operation.read, Value.get?, hop, pointerAt, hp, Pointer.parse_text, valueAt, hx]
      rfl
    | remove p =>
      have hp := h "path" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp
      simp [Operation.read, Value.get?, hop, pointerAt, hp, Pointer.parse_text]
      rfl
    | replace p x =>
      have hp := h "path" (by simp [keys, members])
      have hx := h "value" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp hx
      simp [Operation.read, Value.get?, hop, pointerAt, hp, Pointer.parse_text, valueAt, hx]
      rfl
    | move f p =>
      have hf := h "from" (by simp [keys, members])
      have hp := h "path" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp hf
      simp [Operation.read, Value.get?, hop, pointerAt, hp, hf, Pointer.parse_text]
      rfl
    | copy f p =>
      have hf := h "from" (by simp [keys, members])
      have hp := h "path" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp hf
      simp [Operation.read, Value.get?, hop, pointerAt, hp, hf, Pointer.parse_text]
      rfl
    | test p x =>
      have hp := h "path" (by simp [keys, members])
      have hx := h "value" (by simp [keys, members])
      simp [members, name, lookup_cons] at hop hp hx
      simp [Operation.read, Value.get?, hop, pointerAt, hp, Pointer.parse_text, valueAt, hx]
      rfl

/-! ### Parts -/

theorem holds_toValue (a : Operation) : a.Holds (toValue a) := by
  rw [toValue_eq]
  exact ⟨_, rfl, fun k _ => get?_tableOf a.members k⟩

/-- A part of a list of members has each of its members in the list, below its key. -/
theorem membersPart_mem : ∀ {A B : List (String × Value)}, MembersPart A B → ∀ m ∈ A, ∃ v, (m.1, v) ∈ B ∧ m.2.Part v
  | _, _, .nil, _, hm => nomatch hm
  | _, _, .keep (k := k) (w := w) h t, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨w, List.mem_cons_self, h⟩
    · obtain ⟨v, hv, hp⟩ := membersPart_mem t m hm
      exact ⟨v, List.mem_cons_of_mem _ hv, hp⟩
  | _, _, .drop t, m, hm => by
    obtain ⟨v, hv, hp⟩ := membersPart_mem t m hm
    exact ⟨v, List.mem_cons_of_mem _ hv, hp⟩

/-- A part of a list of members whose keys `keep` keeps is a part of the members of the list that it keeps. -/
theorem membersPart_filter {keep : String → Bool} : ∀ {A B : List (String × Value)}, MembersPart A B →
    (∀ m ∈ A, keep m.1 = true) → MembersPart A (B.filter fun m => keep m.1)
  | _, _, .nil, _ => .nil
  | _, _, .keep (k := k) h t, hk => by
    rw [List.filter_cons, ite_eq_left (hk _ List.mem_cons_self)]
    exact .keep h (membersPart_filter t fun m hm => hk m (List.mem_cons_of_mem _ hm))
  | _, _, .drop (m := m) t, hk => by
    rw [List.filter_cons]
    split
    · exact .drop (membersPart_filter t hk)
    · exact membersPart_filter t hk

theorem filterMap_map_id (keys : List String) (l : List (String × Value)) :
    (l.filterMap fun (k, v) => (List.lookup k (keys.map fun k => (k, (id : Value → Value)))).map fun f => (k, f v)) =
      l.filter fun m => decide (m.1 ∈ keys) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.filterMap_cons, List.filter_cons, ← ih]
    obtain ⟨k, v⟩ := m
    simp only [lookup_map_id]
    by_cases hk : k ∈ keys <;> simp [hk]

theorem view_table (ms : Members none) :
    ∃ V : Members none, view (.table ms) = .table V ∧
      V.toList = ms.toList.filter fun m => decide (m.1 ∈ viewKeys (ms.toList.lookup "op")) :=
  ⟨_, rfl, by rw [Value.keepWith_members, filterMap_map_id]; rfl⟩

theorem view_max (b : Operation) (w : Value) (h : (toValue b).Part w) : (toValue b).Part (view w) := by
  obtain ⟨T, hT⟩ := toValue_table b
  rw [hT] at h ⊢
  cases h with
  | @table _ ms hp =>
    have hlook : ∀ k, T.toList.lookup k = b.members.lookup k := fun k => by
      have := get?_toValue b k
      rwa [hT] at this
    have hmem : ∀ m ∈ T.toList, m.1 ∈ b.keys := fun m hm => by
      have := Members.lookup_of_mem T hm
      rw [hlook] at this
      exact List.mem_map_of_mem (mem_of_lookup this)
    have hop : ms.toList.lookup "op" = some (.string b.name) := by
      have hin : ("op", Value.string b.name) ∈ T.toList := mem_of_lookup ((hlook "op").trans (lookup_op b))
      obtain ⟨v, hv, hpv⟩ := membersPart_mem hp _ hin
      cases hpv
      exact Members.lookup_of_mem ms hv
    obtain ⟨V, hV, hVl⟩ := view_table ms
    rw [hV]
    refine .table ?_
    rw [hVl, hop]
    exact membersPart_filter (keep := fun k => decide (k ∈ viewKeys (some (.string b.name)))) hp
      fun m hm => decide_eq_true ((mem_viewKeys b m.1).mpr (hmem m hm))

theorem view_part (w : Value) : (view w).Part w :=
  Value.keepWith_part (fun p hp u => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    exact Value.Part.refl u) w

end Operation

instance : LawfulValue Operation where
  fromValue_iff a w := (Operation.read_eq_ok_iff a w).trans (Operation.view_eq_toValue_iff a w).symm
  view_toValue a := (Operation.view_eq_toValue_iff a (toValue a)).mpr (Operation.holds_toValue a)
  view_part := Operation.view_part
  view_max := Operation.view_max

theorem lawful_operation :
    (∀ (a : Operation) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Operation) w = toValue a) ∧
      (∀ a : Operation, FromValue.view (α := Operation) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Operation) w).Part w) ∧
      (∀ (b : Operation) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Operation) w)) :=
  LawfulValue.laws

theorem view_operation (w : Value) : FromValue.view (α := Operation) w = Operation.view w :=
  rfl

theorem lawful_operation_rejects_failure :
    kill% lawful_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  intro ⟨h, _⟩
  cases (h (.remove ⟨[]⟩) (toValue (Operation.remove ⟨[]⟩))).mpr rfl

theorem view_operation_rejects_whole : kill% view_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  intro h
  exact absurd (h (.table (.cons "z" rfl .null .nil))) (by decide)

end ExactJSON
