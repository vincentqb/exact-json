module

public import ExactJSONPatch.Diff
public import ExactJSONPatch.EditLaws
meta import ExactJSON.Kill

/-!
The diff's laws. Each is proved by induction on the first value (`Value.induction`), as the diff recurses into it.

The diff of a value with itself is empty (`diff_self`): each item, and each member, is diffed with itself.

The diff patches the first value into the second (`diff_patch`). It is made of edits (`edits_diffList`), so an edit
done below a token is the edit done to the part there (`patchList_under`). Two arrays: the diff below each index up to
the shorter length makes each item the other's, and the further `add`s and `remove`s are each at the end, from the
array that the items before make (`patchList_diffItems`). Two tables: the diff of their members holds the second's
member at each key of either, as the merge reaches the key: at a key of only the first the member is removed, of only
the second it is added, and of both it is patched (`merges_diffMembers`, `Merges`), and so is the second table.

The diff of a value with a part replaced is the diff of the part, below its place (`diff_local`): one token down, the
diff of the other parts of the container is empty, as they are the same (`diffList_replaceAt`).
-/

public section

namespace ExactJSON

namespace Value

/-! ### Unfolding the diff -/

theorem diffList_array (xs ys : List Value) : (Value.array ⟨xs⟩).diffList (.array ⟨ys⟩) = diffItems 0 xs ys := rfl

theorem diffList_table (ms ns : Members none) : (Value.table ms).diffList (.table ns) = diffMembers ms ns.toList := rfl

theorem diffItems_cons (i : Nat) (x : Value) (xs : List Value) (y : Value) (ys : List Value) :
    diffItems i (x :: xs) (y :: ys) = (diffList x y).map (·.under ⟨[toString i]⟩) ++ diffItems (i + 1) xs ys := rfl

theorem diffItems_nil (i : Nat) (ys : List Value) : diffItems i [] ys = addItems i ys := rfl

theorem diffItems_cons_nil (i : Nat) (x : Value) (xs : List Value) :
    diffItems i (x :: xs) [] = removeItems i (xs.length + 1) := rfl

theorem diffMembers_nil {lo : Option String} (ns : List (String × Value)) :
    diffMembers (lo := lo) .nil ns = ns.map fun m => .add ⟨[m.1]⟩ m.2 := rfl

theorem diffMembers_cons {lo : Option String} (k : String) (h : lo.all (· < k) = true) (u : Value)
    (ms : Members (some k)) (ns : List (String × Value)) :
    diffMembers (.cons k h u ms) ns = diffMember k (diffList u) (diffMembers ms) ns := rfl

theorem diffMember_nil (k : String) (d : Value → List Operation) (rest : List (String × Value) → List Operation) :
    diffMember k d rest [] = .remove ⟨[k]⟩ :: rest [] := rfl

theorem diffMember_lt {k l : String} (h : k < l) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation) (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((l, v) :: ns) = .remove ⟨[k]⟩ :: rest ((l, v) :: ns) := by
  rw [diffMember, ite_eq_left h]

theorem diffMember_gt {k l : String} (h : l < k) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation) (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((l, v) :: ns) = .add ⟨[l]⟩ v :: diffMember k d rest ns := by
  rw [diffMember, ite_eq_right fun h' => Std.lt_irrefl (Std.lt_trans h h'), ite_eq_left h]

theorem diffMember_self (k : String) (d : Value → List Operation) (rest : List (String × Value) → List Operation)
    (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((k, v) :: ns) = (d v).map (·.under ⟨[k]⟩) ++ rest ns := by
  rw [diffMember, ite_eq_right Std.lt_irrefl, ite_eq_right Std.lt_irrefl]

/-- The diff of an array with a value that is not an array is the diff of two values that hold no parts. -/
theorem diffList_array_left (xs : List Value) (b : Value) :
    (∃ ys, b = .array ⟨ys⟩) ∨ (Value.array ⟨xs⟩).diffList b = leafDiff (.array ⟨xs⟩) b := by
  cases b <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

/-- The diff of a table with a value that is not a table is the diff of two values that hold no parts. -/
theorem diffList_table_left (ms : Members none) (b : Value) :
    (∃ ns, b = .table ns) ∨ (Value.table ms).diffList b = leafDiff (.table ms) b := by
  cases b <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

/-! ### Induction on values -/

mutual

private theorem induction_value {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b) → P a) : ∀ a, P a
  | .array ⟨xs⟩ => array xs (induction_items array table leaf xs)
  | .table ms => table ms (induction_members array table leaf ms)
  | .null => leaf _ fun b => by cases b <;> rfl
  | .string _ => leaf _ fun b => by cases b <;> rfl
  | .integer _ => leaf _ fun b => by cases b <;> rfl
  | .decimal _ => leaf _ fun b => by cases b <;> rfl
  | .boolean _ => leaf _ fun b => by cases b <;> rfl

private theorem induction_items {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b) → P a) : ∀ xs : List Value, ∀ x ∈ xs, P x
  | [] => fun _ h => nomatch h
  | x :: xs => List.forall_mem_cons.mpr ⟨induction_value array table leaf x, induction_items array table leaf xs⟩

private theorem induction_members {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b) → P a) : ∀ {lo : Option String} (ms : Members lo),
    ∀ m ∈ ms.toList, P m.2
  | _, .nil => fun _ h => nomatch h
  | _, .cons _ _ v ms =>
    List.forall_mem_cons.mpr ⟨induction_value array table leaf v, induction_members array table leaf ms⟩

end

/-- Induction on values, as the diff recurses: what holds of each item of an array holds of the array, what holds of
the value of each member of a table holds of the table, and it holds of each value whose diff with any other is the
diff of two values that hold no parts. -/
theorem induction {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b) → P a) (a : Value) : P a :=
  induction_value array table leaf a

/-! ### The diff of a value with itself -/

theorem diffItems_self_of {xs : List Value} (h : ∀ x ∈ xs, x.diffList x = []) : ∀ i, diffItems i xs xs = [] := by
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [diffItems_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem diffMembers_self_of : ∀ {lo : Option String} (ms : Members lo), (∀ m ∈ ms.toList, m.2.diffList m.2 = []) →
    diffMembers ms ms.toList = []
  | _, .nil, _ => rfl
  | _, .cons k hk u ms, h => by
    show diffMembers (.cons k hk u ms) ((k, u) :: ms.toList) = []
    rw [diffMembers_cons, diffMember_self, h (k, u) List.mem_cons_self,
      diffMembers_self_of ms fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rfl

theorem diffList_self : ∀ a : Value, a.diffList a = [] :=
  induction (fun xs ih => by rw [diffList_array]; exact diffItems_self_of ih 0)
    (fun ms ih => by rw [diffList_table]; exact diffMembers_self_of ms ih)
    (fun a h => by rw [h a, leafDiff, ite_eq_left rfl])

theorem diffItems_self (xs : List Value) (i : Nat) : diffItems i xs xs = [] :=
  diffItems_self_of (fun x _ => diffList_self x) i

theorem diffMembers_self {lo : Option String} (ms : Members lo) : diffMembers ms ms.toList = [] :=
  diffMembers_self_of ms fun m _ => diffList_self m.2

/-! ### A diff is made of edits -/

theorem edits_map_under {ops : List Operation} (h : ∀ op ∈ ops, op.Edit) (p : Pointer) :
    ∀ op ∈ ops.map (·.under p), op.Edit := by
  intro op hop
  obtain ⟨op', hop', rfl⟩ := List.mem_map.mp hop
  exact (h op' hop').under p

theorem edits_leafDiff (a b : Value) : ∀ op ∈ leafDiff a b, op.Edit := by
  intro op h
  unfold leafDiff at h
  split at h
  · cases h
  · rw [List.mem_singleton.mp h]
    trivial

theorem edits_addItems : ∀ (i : Nat) (ys : List Value), ∀ op ∈ addItems i ys, op.Edit
  | _, [] => fun _ h => nomatch h
  | i, y :: ys => fun op h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.cons_ne_nil _ _
    · exact edits_addItems (i + 1) ys op h

theorem edits_removeItems (i : Nat) : ∀ n, ∀ op ∈ removeItems i n, op.Edit
  | 0 => fun _ h => nomatch h
  | n + 1 => fun op h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.cons_ne_nil _ _
    · exact edits_removeItems i n op h

theorem edits_diffItems {xs : List Value} (h : ∀ x ∈ xs, ∀ b, ∀ op ∈ x.diffList b, op.Edit) :
    ∀ i ys, ∀ op ∈ diffItems i xs ys, op.Edit := by
  induction xs with
  | nil => intro i ys; rw [diffItems_nil]; exact edits_addItems i ys
  | cons x xs ih =>
    intro i ys
    cases ys with
    | nil => rw [diffItems_cons_nil]; exact edits_removeItems i _
    | cons y ys =>
      rw [diffItems_cons]
      intro op hop
      rcases List.mem_append.mp hop with hop | hop
      · exact edits_map_under (h x List.mem_cons_self y) _ op hop
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (i + 1) ys op hop

theorem edits_diffMember (k : String) {d : Value → List Operation} {rest : List (String × Value) → List Operation}
    (hd : ∀ b, ∀ op ∈ d b, op.Edit) (hr : ∀ ns, ∀ op ∈ rest ns, op.Edit) :
    ∀ ns, ∀ op ∈ diffMember k d rest ns, op.Edit
  | [] => by
    rw [diffMember_nil]
    intro op hop
    rcases List.mem_cons.mp hop with rfl | hop
    · exact List.cons_ne_nil _ _
    · exact hr [] op hop
  | (l, v) :: ns => by
    rcases Std.lt_trichotomy k l with h | rfl | h
    · rw [diffMember_lt h]
      intro op hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact List.cons_ne_nil _ _
      · exact hr _ op hop
    · rw [diffMember_self]
      intro op hop
      rcases List.mem_append.mp hop with hop | hop
      · exact edits_map_under (hd v) _ op hop
      · exact hr ns op hop
    · rw [diffMember_gt h]
      intro op hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact List.cons_ne_nil _ _
      · exact edits_diffMember k hd hr ns op hop

theorem edits_diffMembers : ∀ {lo : Option String} (ms : Members lo),
    (∀ m ∈ ms.toList, ∀ b, ∀ op ∈ m.2.diffList b, op.Edit) → ∀ ns, ∀ op ∈ diffMembers ms ns, op.Edit
  | _, .nil, _, ns => by
    rw [diffMembers_nil]
    intro op hop
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hop
    exact List.cons_ne_nil _ _
  | _, .cons k _ u ms, h, ns => by
    rw [diffMembers_cons]
    exact edits_diffMember k (h (k, u) List.mem_cons_self)
      (edits_diffMembers ms fun m hm => h m (List.mem_cons_of_mem _ hm)) ns

/-- The diff of two values is made of edits. -/
theorem edits_diffList : ∀ a b : Value, ∀ op ∈ a.diffList b, op.Edit :=
  induction (P := fun a => ∀ b, ∀ op ∈ a.diffList b, op.Edit)
    (fun xs ih b => by
      rcases diffList_array_left xs b with ⟨ys, rfl⟩ | h
      · rw [diffList_array]; exact edits_diffItems ih 0 ys
      · rw [h]; exact edits_leafDiff _ _)
    (fun ms ih b => by
      rcases diffList_table_left ms b with ⟨ns, rfl⟩ | h
      · rw [diffList_table]; exact edits_diffMembers ms ih ns.toList
      · rw [h]; exact edits_leafDiff _ _)
    (fun a h b => by rw [h b]; exact edits_leafDiff a b)

/-! ### The diff patches the first value into the second: arrays -/

theorem patchList_leafDiff (a b : Value) : a.patchList (leafDiff a b) = some b := by
  unfold leafDiff
  split
  · rename_i h
    rw [h]
    rfl
  · rfl

theorem toString_ne_dash (i : Nat) : toString i ≠ "-" := fun h => by
  have := arrayIndex_toString i
  rw [h, show arrayIndex? "-" = none by decide] at this
  cases this

theorem addAt?_array {t : String} (ht : t ≠ "-") (xs : List Value) (x : Value) :
    (Value.array ⟨xs⟩).addAt? t x =
      (arrayIndex? t).bind fun i => if i ≤ xs.length then some (.array ⟨xs.take i ++ x :: xs.drop i⟩) else none := by
  dsimp only [Value.addAt?]
  rw [ite_eq_right ht]
  rfl

theorem removeAt?_array (xs : List Value) (t : String) :
    (Value.array ⟨xs⟩).removeAt? t =
      (arrayIndex? t).bind fun i => if i < xs.length then some (.array ⟨xs.eraseIdx i⟩) else none := rfl

/-- An `add` at the index of the end of an array adds an item there. -/
theorem apply_add_end (pre : List Value) (y : Value) :
    (Operation.add ⟨[toString pre.length]⟩ y).apply (.array ⟨pre⟩) = some (.array ⟨pre ++ [y]⟩) := by
  show Value.addAt? (.array ⟨pre⟩) (toString pre.length) y = _
  rw [addAt?_array (toString_ne_dash _), arrayIndex_toString, Option.bind_some, ite_eq_left (Nat.le_refl _),
    List.take_length, List.drop_length]

/-- A `remove` at the last index of an array takes the last item away. -/
theorem apply_remove_last (pre : List Value) (z : Value) :
    (Operation.remove ⟨[toString pre.length]⟩).apply (.array ⟨pre ++ [z]⟩) = some (.array ⟨pre⟩) := by
  show Value.removeAt? (.array ⟨pre ++ [z]⟩) (toString pre.length) = _
  rw [removeAt?_array, arrayIndex_toString, Option.bind_some,
    ite_eq_left (by rw [List.length_append]; exact Nat.lt_succ_self _),
    List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self, List.eraseIdx_cons_zero, List.append_nil]

theorem patchList_addItems : ∀ (ys pre : List Value),
    (Value.array ⟨pre⟩).patchList (addItems pre.length ys) = some (.array ⟨pre ++ ys⟩)
  | [], pre => by rw [List.append_nil]; rfl
  | y :: ys, pre => by
    rw [addItems, patchList_cons, apply_add_end, Option.bind_some]
    have := patchList_addItems ys (pre ++ [y])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
    exact this

theorem patchList_removeItems : ∀ (n : Nat) (pre zs : List Value), zs.length = n →
    (Value.array ⟨pre ++ zs⟩).patchList (removeItems pre.length n) = some (.array ⟨pre⟩)
  | 0, pre, zs, h => by rw [List.length_eq_zero_iff.mp h, List.append_nil]; rfl
  | n + 1, pre, zs, h => by
    rcases List.eq_nil_or_concat zs with rfl | ⟨zs, z, rfl⟩
    · cases h
    · rw [List.concat_eq_append, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h
      rw [List.concat_eq_append, removeItems, patchList_cons, ← h, ← List.length_append, ← List.append_assoc,
        apply_remove_last, Option.bind_some, h]
      exact patchList_removeItems n pre zs h

theorem patchList_diffItems : ∀ (xs : List Value), (∀ x ∈ xs, ∀ b, x.patchList (x.diffList b) = some b) →
    ∀ (pre ys : List Value),
      (Value.array ⟨pre ++ xs⟩).patchList (diffItems pre.length xs ys) = some (.array ⟨pre ++ ys⟩)
  | [], _, pre, ys => by rw [List.append_nil, diffItems_nil]; exact patchList_addItems ys pre
  | x :: xs, _, pre, [] => by
    rw [diffItems_cons_nil, List.append_nil]
    exact patchList_removeItems _ pre (x :: xs) rfl
  | x :: xs, h, pre, y :: ys => by
    have hc : (Value.array ⟨pre ++ x :: xs⟩).child? (toString pre.length) = some x := by
      rw [child?_array, arrayIndex_toString, Option.bind_some]
      simp
    have hr : (Value.array ⟨pre ++ x :: xs⟩).replaceAt? (toString pre.length) y = some (.array ⟨pre ++ [y] ++ xs⟩) := by
      rw [replaceAt?_array, arrayIndex_toString, Option.bind_some]
      simp
    rw [diffItems_cons, patchList_append, patchList_under (edits_diffList x y) hc, h x List.mem_cons_self y,
      Option.bind_some, hr, Option.bind_some]
    have := patchList_diffItems xs (fun z hz => h z (List.mem_cons_of_mem _ hz)) (pre ++ [y]) ys
    simp only [List.length_append, List.length_singleton] at this
    rw [this, List.append_assoc, List.singleton_append]

/-! ### The diff patches the first value into the second: tables -/

theorem lookup_eq_none_of_isSome {l : List (String × Value)} {a b : String} (h₁ : l.lookup a = none)
    (h₂ : (l.lookup b).isSome) : b ≠ a := fun e => by
  rw [e, h₁] at h₂
  cases h₂

/-- The patch `ops` applied to a table `T` that holds the members `ms`, and none of the keys of `ns` that `ms` does
not have, holds at each key of `ms` or `ns` what `ns` holds there, and elsewhere what `T` holds. -/
def Merges (ms ns : List (String × Value)) (ops : List Operation) : Prop :=
  ∀ T : Members none, (∀ m ∈ ms, T.toList.lookup m.1 = some m.2) →
    (∀ k, ms.lookup k = none → (ns.lookup k).isSome → T.toList.lookup k = none) →
    ∃ T' : Members none, (Value.table T).patchList ops = some (.table T') ∧
      ∀ k, T'.toList.lookup k = if (ms.lookup k).isSome ∨ (ns.lookup k).isSome then ns.lookup k else T.toList.lookup k

theorem lookup_tableOf_cons (T : Members none) (l : String) (v : Value) :
    ∃ T1 : Members none, Value.tableOf ((l, v) :: T.toList) = .table T1 ∧
      ∀ k, T1.toList.lookup k = if k = l then some v else T.toList.lookup k := by
  obtain ⟨T1, hT1⟩ : ∃ T1, Value.tableOf ((l, v) :: T.toList) = .table T1 := ⟨_, rfl⟩
  refine ⟨T1, hT1, fun k => ?_⟩
  have := get?_tableOf_cons l v T.toList k
  rwa [hT1] at this

theorem merges_adds : ∀ (ns : List (String × Value)), (ns.map (·.1)).Pairwise (· < ·) →
    Merges [] ns (ns.map fun m => .add ⟨[m.1]⟩ m.2)
  | [], _ => fun T _ _ => ⟨T, rfl, fun k => by simp⟩
  | (l, v) :: ns, hs => fun T _ hB => by
    have hs' : (ns.map (·.1)).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hnl : ns.lookup l = none :=
      lookup_eq_none_of_lt fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    obtain ⟨T1, hT1, h1⟩ := lookup_tableOf_cons T l v
    obtain ⟨T', hp, hT'⟩ := merges_adds ns hs' T1 (fun _ h => nomatch h) fun k' _ hn => by
      have e : k' ≠ l := lookup_eq_none_of_isSome hnl hn
      rw [h1, ite_eq_right e]
      exact hB k' rfl (by rw [lookup_cons_ne e]; exact hn)
    refine ⟨T', ?_, fun k' => ?_⟩
    · simp only [List.map_cons]
      rw [patchList_cons, apply_add_table, Option.bind_some, hT1, hp]
    · rw [hT', h1]
      by_cases e : k' = l
      · subst e
        rw [hnl, List.lookup_cons_self]
        simp
      · rw [ite_eq_right e, lookup_cons_ne e]

theorem merges_diffMember {k : String} {u : Value} {rk : List (String × Value)} (hk : ∀ m ∈ rk, k < m.1)
    (hu : ∀ b, u.patchList (u.diffList b) = some b) {rest : List (String × Value) → List Operation}
    (hrest : ∀ ns, (ns.map (·.1)).Pairwise (· < ·) → Merges rk ns (rest ns)) :
    ∀ ns, (ns.map (·.1)).Pairwise (· < ·) → Merges ((k, u) :: rk) ns (diffMember k (diffList u) rest ns)
  | [], _ => fun T hA _ => by
    have hrk : rk.lookup k = none := lookup_eq_none_of_lt hk
    obtain ⟨T1, hp1, h1⟩ := apply_remove_table (hA (k, u) List.mem_cons_self)
    obtain ⟨T', hp, hT'⟩ := hrest [] List.Pairwise.nil T1
      (fun m hm => by rw [h1, ite_eq_right (Std.ne_of_lt (hk m hm)).symm]; exact hA m (List.mem_cons_of_mem _ hm))
      (fun _ _ h => nomatch h)
    refine ⟨T', by rw [diffMember_nil, patchList_cons, hp1, Option.bind_some, hp], fun k' => ?_⟩
    rw [hT', h1]
    by_cases e : k' = k
    · subst e
      rw [hrk, List.lookup_cons_self]
      simp
    · rw [ite_eq_right e, lookup_cons_ne e]
  | (l, v) :: ns, hs => fun T hA hB => by
    have hs' : (ns.map (·.1)).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hl : ∀ m ∈ ns, l < m.1 := fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    have hrk : rk.lookup k = none := lookup_eq_none_of_lt hk
    have hku : T.toList.lookup k = some u := hA (k, u) List.mem_cons_self
    rcases Std.lt_trichotomy k l with hkl | rfl | hlk
    · -- The key `k` is only in the first table: it is removed.
      have hkn : ((l, v) :: ns).lookup k = none := lookup_eq_none_of_lt fun m hm =>
        (List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hkl) fun hm => Std.lt_trans hkl (hl m hm)
      obtain ⟨T1, hp1, h1⟩ := apply_remove_table hku
      obtain ⟨T', hp, hT'⟩ := hrest ((l, v) :: ns) hs T1
        (fun m hm => by rw [h1, ite_eq_right (Std.ne_of_lt (hk m hm)).symm]; exact hA m (List.mem_cons_of_mem _ hm))
        (fun k' hk' hn => by
          rw [h1]
          by_cases e : k' = k
          · rw [ite_eq_left e]
          · rw [ite_eq_right e]
            exact hB k' (by rw [lookup_cons_ne e, hk']) hn)
      refine ⟨T', by rw [diffMember_lt hkl, patchList_cons, hp1, Option.bind_some, hp], fun k' => ?_⟩
      rw [hT', h1]
      by_cases e : k' = k
      · subst e
        rw [hrk, hkn, List.lookup_cons_self]
        simp
      · rw [ite_eq_right e, lookup_cons_ne e]
    · -- The key `k` is in both tables: its member is patched by the diff of the two.
      have hkn : ns.lookup k = none := lookup_eq_none_of_lt hl
      obtain ⟨T1, hT1, h1⟩ := lookup_tableOf_cons T k v
      have hc : (Value.table T).child? k = some u := hku
      have hr : (Value.table T).replaceAt? k v = some (.table T1) := by
        rw [replaceAt?_table, hku, ← hT1]
        rfl
      obtain ⟨T', hp, hT'⟩ := hrest ns hs' T1
        (fun m hm => by rw [h1, ite_eq_right (Std.ne_of_lt (hk m hm)).symm]; exact hA m (List.mem_cons_of_mem _ hm))
        (fun k' hk' hn => by
          have e : k' ≠ k := lookup_eq_none_of_isSome hkn hn
          rw [h1, ite_eq_right e]
          exact hB k' (by rw [lookup_cons_ne e, hk']) (by rw [lookup_cons_ne e]; exact hn))
      refine ⟨T', ?_, fun k' => ?_⟩
      · rw [diffMember_self, patchList_append, patchList_under (edits_diffList u v) hc, hu v, Option.bind_some, hr,
          Option.bind_some, hp]
      · rw [hT', h1]
        by_cases e : k' = k
        · subst e
          rw [hrk, hkn, List.lookup_cons_self, List.lookup_cons_self]
          simp
        · rw [ite_eq_right e, lookup_cons_ne e, lookup_cons_ne e]
    · -- The key `l` is only in the second table: it is added.
      have hlt : ∀ m ∈ (k, u) :: rk, l < m.1 := fun m hm =>
        (List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hlk) fun hm => Std.lt_trans hlk (hk m hm)
      have hrl : ((k, u) :: rk).lookup l = none := lookup_eq_none_of_lt hlt
      have hnl : ns.lookup l = none := lookup_eq_none_of_lt hl
      obtain ⟨T1, hT1, h1⟩ := lookup_tableOf_cons T l v
      obtain ⟨T', hp, hT'⟩ := merges_diffMember hk hu hrest ns hs' T1
        (fun m hm => by rw [h1, ite_eq_right (Std.ne_of_lt (hlt m hm)).symm]; exact hA m hm)
        (fun k' hk' hn => by
          have e : k' ≠ l := lookup_eq_none_of_isSome hnl hn
          rw [h1, ite_eq_right e]
          exact hB k' hk' (by rw [lookup_cons_ne e]; exact hn))
      refine ⟨T', by rw [diffMember_gt hlk, patchList_cons, apply_add_table, Option.bind_some, hT1, hp], fun k' => ?_⟩
      rw [hT', h1]
      by_cases e : k' = l
      · subst e
        rw [hrl, hnl, List.lookup_cons_self]
        simp
      · rw [ite_eq_right e, lookup_cons_ne e]

theorem merges_diffMembers : ∀ {lo : Option String} (ms : Members lo),
    (∀ m ∈ ms.toList, ∀ b, m.2.patchList (m.2.diffList b) = some b) →
    ∀ ns, (ns.map (·.1)).Pairwise (· < ·) → Merges ms.toList ns (diffMembers ms ns)
  | _, .nil, _, ns, hs => by rw [diffMembers_nil]; exact merges_adds ns hs
  | _, .cons k _ u ms, h, ns, hs => by
    rw [diffMembers_cons]
    exact merges_diffMember (fun m hm => of_decide_eq_true (Members.toList_above ms m hm)) (h (k, u) List.mem_cons_self)
      (merges_diffMembers ms fun m hm => h m (List.mem_cons_of_mem _ hm)) ns hs

/-- The diff of two values patches the first into the second. -/
theorem patchList_diffList : ∀ a b : Value, a.patchList (a.diffList b) = some b :=
  induction (P := fun a => ∀ b, a.patchList (a.diffList b) = some b)
    (fun xs ih b => by
      rcases diffList_array_left xs b with ⟨ys, rfl⟩ | h
      · rw [diffList_array]; exact patchList_diffItems xs ih [] ys
      · rw [h]; exact patchList_leafDiff _ _)
    (fun ms ih b => by
      rcases diffList_table_left ms b with ⟨ns, rfl⟩ | h
      · rw [diffList_table]
        obtain ⟨T', hp, hT'⟩ := merges_diffMembers ms ih ns.toList (Members.toList_sorted ns) ms
          (fun m hm => Members.lookup_of_mem ms hm) fun _ h _ => h
        rw [hp, table_eq_iff.mpr fun k => ?_]
        rw [hT' k]
        split
        · rfl
        · rename_i hk
          rw [not_or] at hk
          rw [Option.not_isSome_iff_eq_none.mp hk.1, Option.not_isSome_iff_eq_none.mp hk.2]
      · rw [h]; exact patchList_leafDiff _ _)
    (fun a h b => by rw [h b]; exact patchList_leafDiff a b)

/-! ### The diff of a value with a part replaced -/

theorem lookup_map_set (t : String) (c' : Value) : ∀ (l : List (String × Value)) (k : String),
    (l.map fun m => (m.1, if m.1 = t then c' else m.2)).lookup k = (l.lookup k).map fun w => if k = t then c' else w
  | [], _ => rfl
  | (k₁, v₁) :: l, k => by
    simp only [List.map_cons]
    rw [lookup_cons, lookup_cons, lookup_map_set t c' l k]
    by_cases e : k = k₁
    · subst e
      simp
    · simp [e]

theorem map_set_of_lookup {t : String} {c' : Value} : ∀ {l : List (String × Value)}, l.lookup t = none →
    (l.map fun m => (m.1, if m.1 = t then c' else m.2)) = l
  | [], _ => rfl
  | (k, v) :: l, h => by
    have e : k ≠ t := fun e => by
      subst e
      rw [List.lookup_cons_self] at h
      cases h
    rw [lookup_cons_ne (Ne.symm e)] at h
    simp only [List.map_cons]
    rw [ite_eq_right e, map_set_of_lookup h]

theorem diffMembers_local (t : String) (c c' : Value) : ∀ {lo : Option String} (ms : Members lo),
    ms.toList.lookup t = some c →
    diffMembers ms (ms.toList.map fun m => (m.1, if m.1 = t then c' else m.2)) = (c.diffList c').map (·.under ⟨[t]⟩)
  | _, .nil, h => nomatch h
  | _, .cons k hk u ms, h => by
    change ((k, u) :: ms.toList).lookup t = some c at h
    show diffMembers (.cons k hk u ms)
      ((k, if k = t then c' else u) :: ms.toList.map fun m => (m.1, if m.1 = t then c' else m.2)) = _
    rw [diffMembers_cons, diffMember_self]
    by_cases e : k = t
    · subst e
      rw [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      have hms : ms.toList.lookup k = none :=
        lookup_eq_none_of_lt fun m hm => of_decide_eq_true (Members.toList_above ms m hm)
      rw [ite_eq_left rfl, map_set_of_lookup hms, diffMembers_self, List.append_nil]
    · rw [lookup_cons_ne (Ne.symm e)] at h
      rw [ite_eq_right e, diffList_self, List.map_nil, List.nil_append]
      exact diffMembers_local t c c' ms h

theorem diffItems_set (c c' : Value) : ∀ (xs : List Value) (j i : Nat), xs[i]? = some c →
    diffItems j xs (xs.set i c') = (c.diffList c').map (·.under ⟨[toString (j + i)]⟩)
  | [], _, _, h => by simp at h
  | x :: xs, j, 0, h => by
    rw [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.set_cons_zero, diffItems_cons, diffItems_self, List.append_nil, Nat.add_zero]
  | x :: xs, j, i + 1, h => by
    rw [List.getElem?_cons_succ] at h
    rw [List.set_cons_succ, diffItems_cons, diffList_self, List.map_nil, List.nil_append,
      diffItems_set c c' xs (j + 1) i h, show j + 1 + i = j + (i + 1) by omega]

/-- The diff of a value with the part at the token `t` replaced is the diff of the part, below `t`. -/
theorem diffList_replaceAt {a b c c' : Value} {t : String} (hc : a.child? t = some c)
    (hb : a.replaceAt? t c' = some b) : a.diffList b = (c.diffList c').map (·.under ⟨[t]⟩) := by
  cases a with
  | table ms =>
    rw [child?_table] at hc
    rw [replaceAt?_table, hc] at hb
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq] at hb
    obtain ⟨N, hN, hl⟩ := lookup_tableOf_cons ms t c'
    rw [← hb, hN, diffList_table]
    have hk : ((ms.toList.map fun m => (m.1, if m.1 = t then c' else m.2)).map (·.1)) = ms.toList.map (·.1) := by
      rw [List.map_map]
      rfl
    have : N.toList = ms.toList.map fun m => (m.1, if m.1 = t then c' else m.2) := by
      refine eq_of_lookup (Members.toList_sorted N) (hk ▸ Members.toList_sorted ms) fun k => ?_
      rw [hl, lookup_map_set]
      by_cases e : k = t
      · subst e
        rw [hc]
        simp
      · simp [e]
    rw [this]
    exact diffMembers_local t c c' ms hc
  | array items =>
    obtain ⟨xs⟩ := items
    rw [child?_array] at hc
    obtain ⟨i, hi, hx⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hx
    rw [replaceAt?_array, hi, Option.bind_some, ite_eq_left hlt] at hb
    cases hb
    rw [diffList_array, diffItems_set c c' xs 0 i hx, Nat.zero_add, ← eq_toString_of_arrayIndex hi]
  | _ => cases hc

theorem at?_cons (a : Value) (t : String) (ts : List String) : a.at? ⟨t :: ts⟩ = (a.child? t).bind (·.at? ⟨ts⟩) := by
  simp [Value.at?, List.foldlM_cons]

theorem replace?_cons (a y : Value) (t : String) (ts : List String) :
    a.replace? ⟨t :: ts⟩ y = (a.child? t).bind fun c => (c.replace? ⟨ts⟩ y).bind (a.replaceAt? t) := by
  cases ts with
  | nil =>
    show a.replaceAt? t y = _
    cases hc : a.child? t with
    | none => exact replaceAt?_of_child? hc y
    | some c => rfl
  | cons t' ts => exact editAt?_cons_cons _ a t t' ts

theorem map_under_nil (ops : List Operation) : ops.map (·.under ⟨[]⟩) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [List.map_cons, ih, Operation.under_nil]

/-- The diff of a value with the part at the place of the tokens `ts` replaced is the diff of the part, there. -/
theorem diffList_local : ∀ (ts : List String) (a b x y : Value), a.at? ⟨ts⟩ = some x → a.replace? ⟨ts⟩ y = some b →
    a.diffList b = (x.diffList y).map (·.under ⟨ts⟩)
  | [], a, b, x, y, hx, hb => by
    have hx' : a = x := Option.some.inj hx
    have hb' : y = b := Option.some.inj hb
    subst hx' hb'
    rw [map_under_nil]
  | t :: ts, a, b, x, y, hx, hb => by
    rw [at?_cons] at hx
    rw [replace?_cons] at hb
    obtain ⟨c, hc, hcx⟩ := Option.bind_eq_some_iff.mp hx
    rw [hc, Option.bind_some] at hb
    obtain ⟨c', hc', hb'⟩ := Option.bind_eq_some_iff.mp hb
    rw [diffList_replaceAt hc hb', diffList_local ts c c' x y hcx hc', List.map_map]
    congr 1
    funext op
    exact Operation.under_under ⟨[t]⟩ ⟨ts⟩ op

end Value

/-! ### The laws -/

theorem diff_patch (a b : Value) : a.patch (a.diff b) = some b := by
  rw [Value.diff, Value.patch_toArray]
  exact Value.patchList_diffList a b

theorem diff_self (a : Value) : a.diff a = #[] := by
  rw [Value.diff, Value.diffList_self]

theorem diff_local (a b x y : Value) (p : Pointer) (hx : a.at? p = some x) (hb : a.replace? p y = some b) :
    a.diff b = (x.diff y).map (·.under p) := by
  obtain ⟨ts⟩ := p
  rw [Value.diff, Value.diff, List.map_toArray, Value.diffList_local ts a b x y hx hb]

theorem diff_patch_rejects_empty : kill% diff_patch (Value.diff := fun _ _ => #[]) := fun h => by
  have h' : Value.patchList .null [] = some (.boolean true) :=
    (Value.patch_toArray .null []).symm.trans (h .null (.boolean true))
  cases h'

theorem diff_self_rejects_root : kill% diff_self (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := fun h => by
  have := h .null
  cases this

theorem diff_local_rejects_root :
    kill% diff_local (Value.diff := fun a b => if a = b then #[] else #[.replace ⟨[]⟩ b]) := fun h => by
  have := h (.array ⟨[.null]⟩) (.array ⟨[.boolean true]⟩) .null (.boolean true) ⟨["0"]⟩ (by decide) (by decide)
  dsimp only at this
  rw [ite_eq_right (by decide), ite_eq_right (by decide), List.map_toArray] at this
  cases this

end ExactJSON
