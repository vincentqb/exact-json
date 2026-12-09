module

public import ExactJSONPatch.PointerLaws
public import ExactJSONPatch.Lookup

/-!
What the operations of a diff do. A diff is made of edits (`Operation.Edit`): an `add` or a `remove` below the root,
or a `replace`. An edit done below a token is the edit done to the part there, which then takes the part's place
(`Operation.apply_under`), and so is a patch of edits (`Value.patchList_under`): the part at the token is patched, and
the patched part replaces it. For that, a part replaced by itself leaves its container as it is (`replaceAt?_self`),
and a part replaced by another can be replaced again as if it had not been (`replaceAt?_of_child`). In a table, an
`add` at a key sets its member (`apply_add_table`), and a `remove` takes it away (`apply_remove_table`).
-/

public section

namespace ExactJSON

/-! ### Patches as lists of operations -/

/-- The operations `ops` applied to `v` in turn, as `Value.patch` applies an array of them. -/
@[expose] def Value.patchList (v : Value) (ops : List Operation) : Option Value := ops.foldlM (fun v op => op.apply v) v

theorem Value.patch_toArray (v : Value) (ops : List Operation) : v.patch ops.toArray = v.patchList ops := by
  rw [Value.patch, List.foldlM_toArray]
  rfl

@[simp] theorem Value.patchList_nil (v : Value) : v.patchList [] = some v := rfl

theorem Value.patchList_cons (v : Value) (op : Operation) (ops : List Operation) :
    v.patchList (op :: ops) = (op.apply v).bind (·.patchList ops) := by
  simp only [Value.patchList, List.foldlM_cons]
  rfl

theorem Value.patchList_append (v : Value) (ops ops' : List Operation) :
    v.patchList (ops ++ ops') = (v.patchList ops).bind (·.patchList ops') := by
  simp only [Value.patchList, List.foldlM_append]
  rfl

/-! ### Operations below a token -/

theorem Operation.under_nil (op : Operation) : op.under ⟨[]⟩ = op := by
  cases op <;> rfl

theorem Operation.under_under (p q : Pointer) (op : Operation) :
    (op.under q).under p = op.under ⟨p.tokens ++ q.tokens⟩ := by
  cases op <;> simp [Operation.under, List.append_assoc]

/-- An edit: an `add` or a `remove` below the root, or a `replace`, which is what a diff is made of. Done below a
token, an edit is done to the part there (`apply_under`). -/
@[expose] def Operation.Edit : Operation → Prop
  | .add p _ => p.tokens ≠ []
  | .remove p => p.tokens ≠ []
  | .replace _ _ => True
  | _ => False

theorem Operation.Edit.under {op : Operation} (h : op.Edit) (p : Pointer) : (op.under p).Edit := by
  cases op <;> simp_all [Operation.Edit, Operation.under]

/-! ### Parts at a token -/

namespace Value

theorem child?_table (ms : Members none) (t : String) : (Value.table ms).child? t = ms.toList.lookup t := rfl

theorem child?_array (xs : List Value) (t : String) :
    (Value.array ⟨xs⟩).child? t = (arrayIndex? t).bind (xs[·]?) := by
  simp [Value.child?]

theorem replaceAt?_table (ms : Members none) (t : String) (x : Value) :
    (Value.table ms).replaceAt? t x =
      if (ms.toList.lookup t).isSome then some (tableOf ((t, x) :: ms.toList)) else none := rfl

theorem replaceAt?_array (xs : List Value) (t : String) (x : Value) :
    (Value.array ⟨xs⟩).replaceAt? t x =
      (arrayIndex? t).bind fun i => if i < xs.length then some (.array ⟨xs.set i x⟩) else none := rfl

theorem get?_tableOf_cons (t : String) (x : Value) (l : List (String × Value)) (k : String) :
    (tableOf ((t, x) :: l)).get? k = if k = t then some x else l.lookup k := by
  rw [get?_tableOf, lookup_cons]

theorem tableOf_congr {l₁ l₂ : List (String × Value)} (h : ∀ k, l₁.lookup k = l₂.lookup k) :
    tableOf l₁ = tableOf l₂ := by
  obtain ⟨ms, hms⟩ : ∃ ms, tableOf l₂ = .table ms := ⟨_, rfl⟩
  rw [hms]
  exact tableOf_eq fun k => (h k).trans (by have := get?_tableOf l₂ k; rw [hms] at this; exact this.symm)

theorem tableOf_table (ms : Members none) : ∃ ns, tableOf ms.toList = .table ns := ⟨_, rfl⟩

/-- Where no part is at the token, none can be replaced. -/
theorem replaceAt?_of_child? {v : Value} {t : String} (h : v.child? t = none) (x : Value) :
    v.replaceAt? t x = none := by
  cases v with
  | table ms =>
    rw [child?_table] at h
    rw [replaceAt?_table, h]
    rfl
  | array items =>
    obtain ⟨xs⟩ := items
    rw [child?_array] at h
    rw [replaceAt?_array]
    cases hi : arrayIndex? t with
    | none => rfl
    | some i =>
      rw [hi, Option.bind_some, List.getElem?_eq_none_iff] at h
      simp [Nat.not_lt.mpr h]
  | _ => rfl

/-- A part replaced by itself leaves the value as it is. -/
theorem replaceAt?_self {v : Value} {t : String} {c : Value} (h : v.child? t = some c) : v.replaceAt? t c = some v := by
  cases v with
  | table ms =>
    rw [child?_table] at h
    rw [replaceAt?_table, h]
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
    exact tableOf_eq fun k => by
      rw [lookup_cons]
      by_cases hk : k = t
      · subst hk; rw [ite_eq_left rfl, h]
      · rw [ite_eq_right hk]
  | array items =>
    obtain ⟨xs⟩ := items
    rw [child?_array] at h
    rw [replaceAt?_array]
    obtain ⟨i, hi, hx⟩ := Option.bind_eq_some_iff.mp h
    rw [hi, Option.bind_some]
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    rw [ite_eq_left hlt, List.set_getElem_self]
  | _ => cases h

/-- Where a part is at the token, it can be replaced by any value, which is then the part there, and which a second
replacement replaces in turn. -/
theorem replaceAt?_of_child {v : Value} {t : String} {c : Value} (h : v.child? t = some c) (x : Value) :
    ∃ w, v.replaceAt? t x = some w ∧ w.child? t = some x ∧ ∀ y, w.replaceAt? t y = v.replaceAt? t y := by
  cases v with
  | table ms =>
    rw [child?_table] at h
    refine ⟨tableOf ((t, x) :: ms.toList), by rw [replaceAt?_table, h]; rfl, ?_, fun y => ?_⟩
    · obtain ⟨ns, hns⟩ : ∃ ns, tableOf ((t, x) :: ms.toList) = .table ns := ⟨_, rfl⟩
      rw [hns, child?_table]
      have := get?_tableOf_cons t x ms.toList t
      rw [hns, ite_eq_left rfl] at this
      exact this
    · obtain ⟨ns, hns⟩ : ∃ ns, tableOf ((t, x) :: ms.toList) = .table ns := ⟨_, rfl⟩
      have hn : ∀ k, ns.toList.lookup k = if k = t then some x else ms.toList.lookup k := fun k => by
        have := get?_tableOf_cons t x ms.toList k
        rwa [hns] at this
      rw [hns, replaceAt?_table, replaceAt?_table, h, hn t, ite_eq_left rfl]
      simp only [Option.isSome_some, ite_true, Option.some.injEq]
      exact tableOf_congr fun k => by
        rw [lookup_cons, lookup_cons, hn k]
        by_cases hk : k = t
        · simp [hk]
        · simp [hk]
  | array items =>
    obtain ⟨xs⟩ := items
    rw [child?_array] at h
    obtain ⟨i, hi, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨.array ⟨xs.set i x⟩, by rw [replaceAt?_array, hi, Option.bind_some, ite_eq_left hlt], ?_, fun y => ?_⟩
    · rw [child?_array, hi, Option.bind_some, List.getElem?_set_self (by simpa using hlt)]
    · rw [replaceAt?_array, replaceAt?_array, hi, Option.bind_some, Option.bind_some, List.length_set,
        List.set_set]
  | _ => cases h

end Value

/-! ### Edits below a token -/

theorem editAt?_cons_cons (f : Value → String → Option Value) (v : Value) (t t' : String) (ts : List String) :
    Value.editAt? f v (t :: t' :: ts) =
      (v.child? t).bind fun c => (Value.editAt? f c (t' :: ts)).bind (v.replaceAt? t) := by
  rw [Value.editAt?]
  · rfl
  · exact List.cons_ne_nil _ _

/-- An edit done below the token `t` of `v` is the edit done to the part at `t`, put in its place. -/
theorem Operation.apply_under {op : Operation} (h : op.Edit) (v : Value) (t : String) :
    (op.under ⟨[t]⟩).apply v = (v.child? t).bind fun c => (op.apply c).bind (v.replaceAt? t) := by
  cases op with
  | add p x =>
    obtain ⟨_ | ⟨t', ts⟩⟩ := p
    · exact absurd rfl h
    · exact editAt?_cons_cons _ v t t' ts
  | remove p =>
    obtain ⟨_ | ⟨t', ts⟩⟩ := p
    · exact absurd rfl h
    · exact editAt?_cons_cons _ v t t' ts
  | replace p x =>
    obtain ⟨_ | ⟨t', ts⟩⟩ := p
    · show v.replaceAt? t x = _
      cases hc : v.child? t with
      | none => exact Value.replaceAt?_of_child? hc x
      | some c => rfl
    · exact editAt?_cons_cons _ v t t' ts
  | move | copy | test => exact absurd h id

/-- A patch of edits done below the token `t` of `v`, where a part is, is the patch done to that part, put in its
place. -/
theorem Value.patchList_under : ∀ {ops : List Operation}, (∀ op ∈ ops, op.Edit) → ∀ {v c : Value} {t : String},
    v.child? t = some c → v.patchList (ops.map (·.under ⟨[t]⟩)) = (c.patchList ops).bind (v.replaceAt? t)
  | [], _, v, c, t, h => by
    rw [List.map_nil, patchList_nil, patchList_nil, Option.bind_some, replaceAt?_self h]
  | op :: ops, he, v, c, t, h => by
    rw [List.map_cons, patchList_cons, patchList_cons, Operation.apply_under (he op List.mem_cons_self), h,
      Option.bind_some]
    cases hc : op.apply c with
    | none => rfl
    | some c₁ =>
      obtain ⟨w, hw, hwc, hwr⟩ := replaceAt?_of_child h c₁
      rw [Option.bind_some, Option.bind_some, hw, Option.bind_some,
        patchList_under (fun op hop => he op (List.mem_cons_of_mem _ hop)) hwc]
      congr 1
      funext y
      exact hwr y

/-! ### Edits of a table -/

namespace Value

theorem apply_add_table (ms : Members none) (k : String) (x : Value) :
    (Operation.add ⟨[k]⟩ x).apply (.table ms) = some (tableOf ((k, x) :: ms.toList)) := rfl

theorem apply_remove_table {ms : Members none} {k : String} {u : Value} (h : ms.toList.lookup k = some u) :
    ∃ ns : Members none, (Operation.remove ⟨[k]⟩).apply (.table ms) = some (.table ns) ∧
      ∀ k', ns.toList.lookup k' = if k' = k then none else ms.toList.lookup k' := by
  refine ⟨Members.ofSorted none (ms.toList.filter (·.1 != k)), ?_, fun k' => ?_⟩
  · show (if ((Value.table ms).get? k).isSome then _ else _) = _
    rw [show (Value.table ms).get? k = ms.toList.lookup k from rfl, h]
    rfl
  · have hs : ((ms.toList.filter (·.1 != k)).map (·.1)).Pairwise (· < ·) :=
      List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) (Members.toList_sorted ms)
    rw [Members.toList_ofSorted_none hs]
    generalize ms.toList = l
    induction l with
    | nil => simp
    | cons m l ih =>
      obtain ⟨k₁, v₁⟩ := m
      rw [List.filter_cons, lookup_cons]
      by_cases hk₁ : k₁ = k
      · subst hk₁
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        rw [ih]
        by_cases hk' : k' = k₁ <;> simp [hk']
      · simp only [bne_iff_ne.mpr hk₁, ite_true]
        rw [lookup_cons, ih]
        by_cases hk' : k' = k₁
        · subst hk'; simp [hk₁]
        · simp [hk']

end Value

end ExactJSON
