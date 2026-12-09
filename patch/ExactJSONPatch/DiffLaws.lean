module

public import ExactJSONPatch.Diff
public import ExactJSONPatch.EditLaws
meta import ExactJSON.Kill

/-!
The diff's laws. Each is proved by induction on the first value (`Value.induction`), as the diff recurses into it.

The diff of two tables is known by lookups (`diffList_table_lookup`): at each member of the first, the merge does what
the diff does by what the second holds at its key (`memberOps`), as the members of the second that the merge has
passed are below the key (`diffMembers_ops`); and the members that it collects to add are those of the second whose
keys the first lacks (`diffMembers_adds`). So the diff is the canonical diff, which looks each key up (`diff_eq`).

The diff of a value with itself is empty (`diff_self`): each item, and each member, is diffed with itself.

The diff patches the first value into the second (`diff_patch`). It is made of edits (`edits_diffList`), so an edit
done below a token is the edit done to the part there (`patchList_under`). Two arrays: the diff below each index up to
the shorter length makes each item the other's, and the further `add`s and `remove`s are each at the end, from the
array that the items before make (`patchList_diffItems`). Two tables: at each key of the first, the member is patched
into the second's, or removed when the second lacks the key, which leaves the second's members at the first's keys
(`patchList_memberOps`); then the `add`s add the second's other members (`patchList_adds`).

The diff of a value with a part replaced is the diff of the part, below its place (`diff_local`): one token down, the
diff of the other parts of the container is empty, as they are the same (`diffList_replaceAt`).
-/

public section

namespace ExactJSON

namespace Value

/-! ### Unfolding the diff -/

theorem diffList_array (xs ys : List Value) : (Value.array ⟨xs⟩).diffList (.array ⟨ys⟩) = diffItems 0 xs ys := rfl

theorem diffList_table (ms ns : Members none) :
    (Value.table ms).diffList (.table ns) =
      (diffMembers ms ns.toList).1 ++ (diffMembers ms ns.toList).2.map fun m => .add ⟨[m.1]⟩ m.2 := rfl

theorem diffItems_cons (i : Nat) (x : Value) (xs : List Value) (y : Value) (ys : List Value) :
    diffItems i (x :: xs) (y :: ys) = (diffList x y).map (·.under ⟨[toString i]⟩) ++ diffItems (i + 1) xs ys := rfl

theorem diffItems_nil (i : Nat) (ys : List Value) : diffItems i [] ys = addItems i ys := rfl

theorem diffItems_cons_nil (i : Nat) (x : Value) (xs : List Value) :
    diffItems i (x :: xs) [] = removeItems i (xs.length + 1) := rfl

theorem diffMembers_cons {lo : Option String} (k : String) (h : lo.all (· < k) = true) (u : Value)
    (ms : Members (some k)) (ns : List (String × Value)) :
    diffMembers (.cons k h u ms) ns = diffMember k (diffList u) (diffMembers ms) ns := rfl

theorem diffMember_nil (k : String) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) :
    diffMember k d rest [] = (.remove ⟨[k]⟩ :: (rest []).1, (rest []).2) := rfl

theorem diffMember_lt {k l : String} (h : k < l) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((l, v) :: ns) = (.remove ⟨[k]⟩ :: (rest ((l, v) :: ns)).1, (rest ((l, v) :: ns)).2) := by
  rw [diffMember, ite_eq_left h]

theorem diffMember_gt {k l : String} (h : l < k) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((l, v) :: ns) = ((diffMember k d rest ns).1, (l, v) :: (diffMember k d rest ns).2) := by
  rw [diffMember, ite_eq_right fun h' => Std.lt_irrefl (Std.lt_trans h h'), ite_eq_left h]

theorem diffMember_self (k : String) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) (v : Value) (ns : List (String × Value)) :
    diffMember k d rest ((k, v) :: ns) = ((d v).map (·.under ⟨[k]⟩) ++ (rest ns).1, (rest ns).2) := by
  rw [diffMember, ite_eq_right Std.lt_irrefl, ite_eq_right Std.lt_irrefl]

/-- The diffs of an array with a value that is not an array are those of two values that hold no parts. -/
theorem diffList_array_left (xs : List Value) (b : Value) :
    (∃ ys, b = .array ⟨ys⟩) ∨ ((Value.array ⟨xs⟩).diffList b = leafDiff (.array ⟨xs⟩) b ∧
      (Value.array ⟨xs⟩).diffSpec b = if .array ⟨xs⟩ = b then #[] else #[.replace ⟨[]⟩ b]) := by
  cases b <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, rfl⟩

/-- The diffs of a table with a value that is not a table are those of two values that hold no parts. -/
theorem diffList_table_left (ms : Members none) (b : Value) :
    (∃ ns, b = .table ns) ∨ ((Value.table ms).diffList b = leafDiff (.table ms) b ∧
      (Value.table ms).diffSpec b = if .table ms = b then #[] else #[.replace ⟨[]⟩ b]) := by
  cases b <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, rfl⟩

/-! ### Induction on values -/

mutual

private theorem induction_value {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b ∧ a.diffSpec b = if a = b then #[] else #[.replace ⟨[]⟩ b]) →
      P a) : ∀ a, P a
  | .array ⟨xs⟩ => array xs (induction_items array table leaf xs)
  | .table ms => table ms (induction_members array table leaf ms)
  | .null => leaf _ fun b => by cases b <;> exact ⟨rfl, rfl⟩
  | .string _ => leaf _ fun b => by cases b <;> exact ⟨rfl, rfl⟩
  | .integer _ => leaf _ fun b => by cases b <;> exact ⟨rfl, rfl⟩
  | .decimal _ => leaf _ fun b => by cases b <;> exact ⟨rfl, rfl⟩
  | .boolean _ => leaf _ fun b => by cases b <;> exact ⟨rfl, rfl⟩

private theorem induction_items {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b ∧ a.diffSpec b = if a = b then #[] else #[.replace ⟨[]⟩ b]) →
      P a) : ∀ xs : List Value, ∀ x ∈ xs, P x
  | [] => fun _ h => nomatch h
  | x :: xs => List.forall_mem_cons.mpr ⟨induction_value array table leaf x, induction_items array table leaf xs⟩

private theorem induction_members {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b ∧ a.diffSpec b = if a = b then #[] else #[.replace ⟨[]⟩ b]) →
      P a) : ∀ {lo : Option String} (ms : Members lo), ∀ m ∈ ms.toList, P m.2
  | _, .nil => fun _ h => nomatch h
  | _, .cons _ _ v ms =>
    List.forall_mem_cons.mpr ⟨induction_value array table leaf v, induction_members array table leaf ms⟩

end

/-- Induction on values, as the diff recurses: what holds of each item of an array holds of the array, what holds of
the value of each member of a table holds of the table, and it holds of each value whose diffs with any other are
those of two values that hold no parts. -/
theorem induction {P : Value → Prop} (array : ∀ xs : List Value, (∀ x ∈ xs, P x) → P (.array ⟨xs⟩))
    (table : ∀ ms : Members none, (∀ m ∈ ms.toList, P m.2) → P (.table ms))
    (leaf : ∀ a, (∀ b, a.diffList b = leafDiff a b ∧ a.diffSpec b = if a = b then #[] else #[.replace ⟨[]⟩ b]) →
      P a) (a : Value) : P a :=
  induction_value array table leaf a

/-! ### The diff of two tables, by lookups -/

/-- What the diff does at the member of the key `k` of the first table, whose diff with a value is `d`, by what the
second holds at `k`: the diff with it, below `k`, or a `remove` of `k` when the second holds nothing there. -/
def memberOps (k : String) (d : Value → List Operation) : Option Value → List Operation
  | some y => (d y).map (·.under ⟨[k]⟩)
  | none => [.remove ⟨[k]⟩]

/-- The merge at a member `(k, u)` of the first table, before the members `rk`, from members `L` of the second that
agree with `N` at the keys of the first: at each member, what the diff does by what `N` holds at its key. -/
theorem diffMember_ops {k : String} {u : Value} {rk N : List (String × Value)} (hk : ∀ m ∈ rk, k < m.1)
    {rest : List (String × Value) → List Operation × List (String × Value)}
    (hrest : ∀ L, (L.map (·.1)).Pairwise (· < ·) → (∀ m ∈ rk, L.lookup m.1 = N.lookup m.1) →
      (rest L).1 = rk.flatMap fun m => memberOps m.1 (diffList m.2) (N.lookup m.1)) :
    ∀ L, (L.map (·.1)).Pairwise (· < ·) → (∀ m ∈ (k, u) :: rk, L.lookup m.1 = N.lookup m.1) →
      (diffMember k (diffList u) rest L).1 =
        ((k, u) :: rk).flatMap fun m => memberOps m.1 (diffList m.2) (N.lookup m.1)
  | [], _, h => by
    rw [diffMember_nil, List.flatMap_cons, ← h (k, u) List.mem_cons_self,
      hrest [] List.Pairwise.nil fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rfl
  | (l, v) :: L, hs, h => by
    have hs' : (L.map (·.1)).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hl : ∀ m ∈ L, l < m.1 := fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    rcases Std.lt_trichotomy k l with hkl | rfl | hlk
    · -- The key `k` is only in the first table: it is removed.
      have hkn : ((l, v) :: L).lookup k = none := lookup_eq_none_of_lt fun m hm =>
        (List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hkl) fun hm => Std.lt_trans hkl (hl m hm)
      rw [diffMember_lt hkl, List.flatMap_cons, ← h (k, u) List.mem_cons_self, hkn,
        hrest _ hs fun m hm => h m (List.mem_cons_of_mem _ hm)]
      rfl
    · -- The key `k` is in both tables: the diff of the two members, below it.
      rw [diffMember_self, List.flatMap_cons, ← h (k, u) List.mem_cons_self, List.lookup_cons_self,
        hrest L hs' fun m hm => by
          rw [← h m (List.mem_cons_of_mem _ hm), lookup_cons_ne (Std.ne_of_lt (hk m hm)).symm]]
      rfl
    · -- The key `l` is only in the second table: the merge passes it.
      rw [diffMember_gt hlk]
      exact diffMember_ops hk hrest L hs' fun m hm => by
        have e : m.1 ≠ l := (Std.ne_of_lt ((List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hlk)
          fun hm => Std.lt_trans hlk (hk m hm))).symm
        rw [← h m hm, lookup_cons_ne e]

/-- The merge of the members `ms` of the first table, from members `L` of the second that agree with `N` at the keys
of `ms`: at each member of `ms`, what the diff does by what `N` holds at its key. -/
theorem diffMembers_ops : ∀ {lo : Option String} (ms : Members lo) (N L : List (String × Value)),
    (L.map (·.1)).Pairwise (· < ·) → (∀ m ∈ ms.toList, L.lookup m.1 = N.lookup m.1) →
    (diffMembers ms L).1 = ms.toList.flatMap fun m => memberOps m.1 (diffList m.2) (N.lookup m.1)
  | _, .nil, _, _, _, _ => rfl
  | _, .cons k _ u ms, N, L, hs, h => by
    rw [diffMembers_cons]
    exact diffMember_ops (fun m hm => of_decide_eq_true (Members.toList_above ms m hm))
      (fun L' hs' h' => diffMembers_ops ms N L' hs' h') L hs h

/-- The members that the merge at a member `(k, u)` of the first table, before the members `rk`, collects from the
members `L` of the second: those whose keys the first lacks. -/
theorem diffMember_adds {k : String} {u : Value} {rk : List (String × Value)} (hk : ∀ m ∈ rk, k < m.1)
    (d : Value → List Operation) {rest : List (String × Value) → List Operation × List (String × Value)}
    (hrest : ∀ L, (L.map (·.1)).Pairwise (· < ·) → (rest L).2 = L.filter fun m => (rk.lookup m.1).isNone) :
    ∀ L, (L.map (·.1)).Pairwise (· < ·) →
      (diffMember k d rest L).2 = L.filter fun m => (((k, u) :: rk).lookup m.1).isNone
  | [], _ => by rw [diffMember_nil, hrest [] List.Pairwise.nil]; rfl
  | (l, v) :: L, hs => by
    have hs' : (L.map (·.1)).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    have hl : ∀ m ∈ L, l < m.1 := fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    rcases Std.lt_trichotomy k l with hkl | rfl | hlk
    · rw [diffMember_lt hkl, hrest _ hs]
      refine List.filter_congr fun m hm => ?_
      have : k < m.1 := (List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hkl) fun hm => Std.lt_trans hkl (hl m hm)
      rw [lookup_cons_ne (Std.ne_of_lt this).symm]
    · rw [diffMember_self, hrest L hs', List.filter_cons, List.lookup_cons_self, Option.isNone_some,
        ite_eq_right Bool.false_ne_true]
      refine List.filter_congr fun m hm => ?_
      rw [lookup_cons_ne (Std.ne_of_lt (hl m hm)).symm]
    · have hn : ((k, u) :: rk).lookup l = none := lookup_eq_none_of_lt fun m hm =>
        (List.mem_cons.mp hm).elim (fun e => by rw [e]; exact hlk) fun hm => Std.lt_trans hlk (hk m hm)
      rw [diffMember_gt hlk, diffMember_adds hk d hrest L hs', List.filter_cons, hn]
      rfl

/-- The members that the merge of the members `ms` of the first table collects from the members `L` of the second:
those whose keys `ms` lacks. -/
theorem diffMembers_adds : ∀ {lo : Option String} (ms : Members lo) (L : List (String × Value)),
    (L.map (·.1)).Pairwise (· < ·) → (diffMembers ms L).2 = L.filter fun m => (ms.toList.lookup m.1).isNone
  | _, .nil, L, _ => (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | _, .cons k _ u ms, L, hs => by
    rw [diffMembers_cons]
    exact diffMember_adds (fun m hm => of_decide_eq_true (Members.toList_above ms m hm)) _
      (fun L' hs' => diffMembers_adds ms L' hs') L hs

/-- The diff of two tables, by lookups: at each member of the first, what the diff does by what the second holds at
its key, then an `add` of each member of the second whose key the first lacks. -/
theorem diffList_table_lookup (ms ns : Members none) :
    (Value.table ms).diffList (.table ns) =
      (ms.toList.flatMap fun m => memberOps m.1 (diffList m.2) (ns.toList.lookup m.1)) ++
        (ns.toList.filter fun m => (ms.toList.lookup m.1).isNone).map fun m => .add ⟨[m.1]⟩ m.2 := by
  rw [diffList_table, diffMembers_ops ms ns.toList ns.toList (Members.toList_sorted ns) fun _ _ => rfl,
    diffMembers_adds ms ns.toList (Members.toList_sorted ns)]

/-! ### The diff is the canonical diff -/

theorem diffSpec_table (ms ns : Members none) :
    (Value.table ms).diffSpec (.table ns) = membersDiff ms ns ++
      ((ns.toList.filter fun m => (ms.toList.lookup m.1).isNone).map fun m => Operation.add ⟨[m.1]⟩ m.2).toArray :=
  rfl

theorem toList_leaf (a b : Value) :
    (if a = b then #[] else #[.replace ⟨[]⟩ b] : Array Operation).toList = leafDiff a b := by
  unfold leafDiff
  split <;> rfl

theorem removeItems_eq (i : Nat) :
    ∀ n, removeItems i n = (List.range n).reverse.map fun j => .remove ⟨[toString (i + j)]⟩
  | 0 => rfl
  | n + 1 => by rw [removeItems, removeItems_eq i n, List.range_succ, List.reverse_append]; rfl

theorem addItems_eq : ∀ (i : Nat) (ys : List Value),
    addItems i ys = ((List.range ys.length).zip ys).map fun (j, y) => .add ⟨[toString (i + j)]⟩ y
  | _, [] => rfl
  | i, y :: ys => by
    rw [addItems, addItems_eq (i + 1) ys, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.map_cons,
      List.zip_map_left, List.map_map]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    obtain ⟨j, z⟩ := p
    show Operation.add ⟨[toString (i + 1 + j)]⟩ z = .add ⟨[toString (i + (j + 1))]⟩ z
    rw [Nat.add_right_comm, Nat.add_assoc]

theorem diffItems_eq {xs : List Value} (h : ∀ x ∈ xs, ∀ b, x.diffList b = (x.diffSpec b).toList) :
    ∀ i ys, diffItems i xs ys = (itemsDiff i xs ys).toList := by
  induction xs with
  | nil =>
    intro i ys
    cases ys with
    | nil => rfl
    | cons y ys => rw [diffItems_nil, addItems_eq]; rfl
  | cons x xs ih =>
    intro i ys
    cases ys with
    | nil => rw [diffItems_cons_nil, removeItems_eq]; rfl
    | cons y ys =>
      rw [diffItems_cons, h x List.mem_cons_self y, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (i + 1) ys]
      show _ = ((Value.diffSpec x y).map (·.under ⟨[toString i]⟩) ++ itemsDiff (i + 1) xs ys).toList
      rw [Array.toList_append, Array.toList_map]

theorem toList_membersDiff : ∀ {lo : Option String} (ms : Members lo) (ns : Members none),
    (membersDiff ms ns).toList =
      ms.toList.flatMap fun m => memberOps m.1 (fun b => (m.2.diffSpec b).toList) (ns.toList.lookup m.1)
  | _, .nil, _ => rfl
  | _, .cons k _ x ms, ns => by
    rw [membersDiff, Array.toList_append, toList_membersDiff ms ns]
    show _ = memberOps k (fun b => (x.diffSpec b).toList) (ns.toList.lookup k) ++ _
    congr 1
    rw [show (Value.table ns).get? k = ns.toList.lookup k from rfl]
    cases ns.toList.lookup k with
    | some y => exact Array.toList_map
    | none => rfl

theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The diff of two values is the canonical one, as a list. -/
theorem diffList_eq : ∀ a b : Value, a.diffList b = (a.diffSpec b).toList :=
  induction (P := fun a => ∀ b, a.diffList b = (a.diffSpec b).toList)
    (fun xs ih b => by
      rcases diffList_array_left xs b with ⟨ys, rfl⟩ | ⟨h, h'⟩
      · exact diffItems_eq ih 0 ys
      · rw [h, h', toList_leaf])
    (fun ms ih b => by
      rcases diffList_table_left ms b with ⟨ns, rfl⟩ | ⟨h, h'⟩
      · rw [diffList_table_lookup, diffSpec_table, Array.toList_append, toList_membersDiff, List.toList_toArray]
        exact congrArg (· ++ _) (flatMap_congr fun m hm => by rw [funext (ih m hm)])
      · rw [h, h', toList_leaf])
    (fun a h b => by rw [(h b).1, (h b).2, toList_leaf])

/-! ### The diff of a value with itself -/

theorem diffItems_self_of {xs : List Value} (h : ∀ x ∈ xs, x.diffList x = []) : ∀ i, diffItems i xs xs = [] := by
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [diffItems_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem diffMembers_self_of : ∀ {lo : Option String} (ms : Members lo), (∀ m ∈ ms.toList, m.2.diffList m.2 = []) →
    diffMembers ms ms.toList = ([], [])
  | _, .nil, _ => rfl
  | _, .cons k hk u ms, h => by
    show diffMembers (.cons k hk u ms) ((k, u) :: ms.toList) = ([], [])
    rw [diffMembers_cons, diffMember_self, h (k, u) List.mem_cons_self,
      diffMembers_self_of ms fun m hm => h m (List.mem_cons_of_mem _ hm)]
    rfl

theorem diffList_self : ∀ a : Value, a.diffList a = [] :=
  induction (fun xs ih => by rw [diffList_array]; exact diffItems_self_of ih 0)
    (fun ms ih => by rw [diffList_table, diffMembers_self_of ms ih]; rfl)
    (fun a h => by rw [(h a).1, leafDiff, ite_eq_left rfl])

theorem diffItems_self (xs : List Value) (i : Nat) : diffItems i xs xs = [] :=
  diffItems_self_of (fun x _ => diffList_self x) i

theorem diffMembers_self {lo : Option String} (ms : Members lo) : diffMembers ms ms.toList = ([], []) :=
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

theorem edits_memberOps (k : String) {d : Value → List Operation} (hd : ∀ b, ∀ op ∈ d b, op.Edit) :
    ∀ w, ∀ op ∈ memberOps k d w, op.Edit
  | some y => edits_map_under (hd y) _
  | none => fun op h => by
    rw [List.mem_singleton.mp h]
    exact List.cons_ne_nil _ _

/-- The diff of two values is made of edits. -/
theorem edits_diffList : ∀ a b : Value, ∀ op ∈ a.diffList b, op.Edit :=
  induction (P := fun a => ∀ b, ∀ op ∈ a.diffList b, op.Edit)
    (fun xs ih b => by
      rcases diffList_array_left xs b with ⟨ys, rfl⟩ | ⟨h, -⟩
      · rw [diffList_array]; exact edits_diffItems ih 0 ys
      · rw [h]; exact edits_leafDiff _ _)
    (fun ms ih b => by
      rcases diffList_table_left ms b with ⟨ns, rfl⟩ | ⟨h, -⟩
      · rw [diffList_table_lookup]
        intro op hop
        rcases List.mem_append.mp hop with hop | hop
        · obtain ⟨m, hm, hop⟩ := List.mem_flatMap.mp hop
          exact edits_memberOps m.1 (ih m hm) _ op hop
        · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hop
          exact List.cons_ne_nil _ _
      · rw [h]; exact edits_leafDiff _ _)
    (fun a h b => by rw [(h b).1]; exact edits_leafDiff a b)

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

theorem lookup_tableOf_cons (T : Members none) (l : String) (v : Value) :
    ∃ T1 : Members none, Value.tableOf ((l, v) :: T.toList) = .table T1 ∧
      ∀ k, T1.toList.lookup k = if k = l then some v else T.toList.lookup k := by
  obtain ⟨T1, hT1⟩ : ∃ T1, Value.tableOf ((l, v) :: T.toList) = .table T1 := ⟨_, rfl⟩
  refine ⟨T1, hT1, fun k => ?_⟩
  have := get?_tableOf_cons l v T.toList k
  rwa [hT1] at this

/-- What the diff does at the members `M` of the first table, from a table `T` that holds them, patches `T` into a
table that holds at each key of `M` what `N`, the second, holds there, and elsewhere what `T` holds. -/
theorem patchList_memberOps {N : List (String × Value)} : ∀ (M : List (String × Value)),
    (M.map (·.1)).Pairwise (· < ·) → (∀ m ∈ M, ∀ b, m.2.patchList (m.2.diffList b) = some b) →
    ∀ T : Members none, (∀ m ∈ M, T.toList.lookup m.1 = some m.2) →
    ∃ T' : Members none,
      (Value.table T).patchList (M.flatMap fun m => memberOps m.1 (diffList m.2) (N.lookup m.1)) = some (.table T') ∧
        ∀ k, T'.toList.lookup k = if (M.lookup k).isSome then N.lookup k else T.toList.lookup k
  | [], _, _, T, _ => ⟨T, rfl, fun _ => rfl⟩
  | (k, u) :: M, hs, hu, T, hT => by
    have hM : ∀ m ∈ M, k < m.1 := fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    have hku : T.toList.lookup k = some u := hT (k, u) List.mem_cons_self
    -- At `k`, the member is patched into what `N` holds there, or removed when `N` holds nothing there.
    obtain ⟨T1, hp1, h1⟩ : ∃ T1 : Members none,
        (Value.table T).patchList (memberOps k (diffList u) (N.lookup k)) = some (.table T1) ∧
          ∀ k', T1.toList.lookup k' = if k' = k then N.lookup k else T.toList.lookup k' := by
      cases N.lookup k with
      | none =>
        obtain ⟨T1, hp, h⟩ := apply_remove_table hku
        exact ⟨T1, by rw [memberOps, patchList_cons, hp]; rfl, h⟩
      | some y =>
        obtain ⟨T1, hT1, h⟩ := lookup_tableOf_cons T k y
        refine ⟨T1, ?_, h⟩
        rw [memberOps, patchList_under (edits_diffList u y) (show (Value.table T).child? k = some u from hku),
          hu (k, u) List.mem_cons_self y, Option.bind_some, replaceAt?_table, hku, ← hT1]
        rfl
    obtain ⟨T', hp, hT'⟩ := patchList_memberOps M (List.pairwise_cons.mp hs).2
      (fun m hm => hu m (List.mem_cons_of_mem _ hm)) T1
      (fun m hm => by rw [h1, ite_eq_right (Std.ne_of_lt (hM m hm)).symm]; exact hT m (List.mem_cons_of_mem _ hm))
    refine ⟨T', by rw [List.flatMap_cons, patchList_append, hp1, Option.bind_some, hp], fun k' => ?_⟩
    rw [hT', h1, lookup_cons]
    by_cases e : k' = k
    · subst e
      rw [lookup_eq_none_of_lt hM, ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right e, ite_eq_right e]

/-- An `add` of each member of `A`, whose keys increase, patches a table `T` into one that holds at each key of `A`
its member there, and elsewhere what `T` holds. -/
theorem patchList_adds : ∀ (A : List (String × Value)), (A.map (·.1)).Pairwise (· < ·) → ∀ T : Members none,
    ∃ T' : Members none, (Value.table T).patchList (A.map fun m => .add ⟨[m.1]⟩ m.2) = some (.table T') ∧
      ∀ k, T'.toList.lookup k = (A.lookup k).or (T.toList.lookup k)
  | [], _, T => ⟨T, rfl, fun _ => rfl⟩
  | (l, v) :: A, hs, T => by
    have hA : ∀ m ∈ A, l < m.1 := fun m hm => (List.pairwise_cons.mp hs).1 m.1 (List.mem_map_of_mem hm)
    obtain ⟨T1, hT1, h1⟩ := lookup_tableOf_cons T l v
    obtain ⟨T', hp, hT'⟩ := patchList_adds A (List.pairwise_cons.mp hs).2 T1
    refine ⟨T', by rw [List.map_cons, patchList_cons, apply_add_table, Option.bind_some, hT1, hp], fun k => ?_⟩
    rw [hT', h1, lookup_cons]
    by_cases e : k = l
    · subst e
      rw [lookup_eq_none_of_lt hA, ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right e, ite_eq_right e]

/-- The members of `l` whose keys `M` lacks have, at a key that `M` lacks, what `l` has there, and nothing elsewhere. -/
theorem lookup_filter_isNone (M l : List (String × Value)) (k : String) :
    (l.filter fun m => (M.lookup m.1).isNone).lookup k = if (M.lookup k).isNone then l.lookup k else none := by
  induction l with
  | nil => split <;> rfl
  | cons m l ih =>
    obtain ⟨k₁, v₁⟩ := m
    rw [List.filter_cons, lookup_cons]
    by_cases e : k = k₁
    · subst e
      by_cases hk : (M.lookup k).isNone = true
      · rw [ite_eq_left hk, ite_eq_left hk, List.lookup_cons_self, ite_eq_left rfl]
      · rw [ite_eq_right hk, ite_eq_right hk, ih, ite_eq_right hk]
    · rw [ite_eq_right e, ← ih]
      split
      · rw [lookup_cons_ne e]
      · rfl

/-- The diff of two values patches the first into the second. -/
theorem patchList_diffList : ∀ a b : Value, a.patchList (a.diffList b) = some b :=
  induction (P := fun a => ∀ b, a.patchList (a.diffList b) = some b)
    (fun xs ih b => by
      rcases diffList_array_left xs b with ⟨ys, rfl⟩ | ⟨h, -⟩
      · rw [diffList_array]; exact patchList_diffItems xs ih [] ys
      · rw [h]; exact patchList_leafDiff _ _)
    (fun ms ih b => by
      rcases diffList_table_left ms b with ⟨ns, rfl⟩ | ⟨h, -⟩
      · obtain ⟨T1, hp1, h1⟩ := patchList_memberOps (N := ns.toList) ms.toList (Members.toList_sorted ms) ih ms
          fun m hm => Members.lookup_of_mem ms hm
        obtain ⟨T2, hp2, h2⟩ := patchList_adds (ns.toList.filter fun m => (ms.toList.lookup m.1).isNone)
          (List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) (Members.toList_sorted ns)) T1
        rw [diffList_table_lookup, patchList_append, hp1, Option.bind_some, hp2, table_eq_iff.mpr fun k => ?_]
        rw [h2, h1, lookup_filter_isNone]
        cases ms.toList.lookup k <;> cases ns.toList.lookup k <;> rfl
      · rw [h]; exact patchList_leafDiff _ _)
    (fun a h b => by rw [(h b).1]; exact patchList_leafDiff a b)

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
    diffMembers ms (ms.toList.map fun m => (m.1, if m.1 = t then c' else m.2)) =
      ((c.diffList c').map (·.under ⟨[t]⟩), [])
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
      rw [ite_eq_left rfl, map_set_of_lookup hms, diffMembers_self]
      exact congrArg (·, []) (List.append_nil _)
    · rw [lookup_cons_ne (Ne.symm e)] at h
      rw [ite_eq_right e, diffList_self, List.map_nil, List.nil_append, diffMembers_local t c c' ms h]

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
    rw [this, diffMembers_local t c c' ms hc]
    exact List.append_nil _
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

theorem diff_eq (a b : Value) : a.diff b = a.diffSpec b := by
  rw [Value.diff, Value.diffList_eq, Array.toArray_toList]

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

theorem diff_eq_rejects_root : kill% diff_eq (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := fun h => by
  have := h .null .null
  cases this

theorem diff_local_rejects_root :
    kill% diff_local (Value.diff := fun a b => if a = b then #[] else #[.replace ⟨[]⟩ b]) := fun h => by
  have := h (.array ⟨[.null]⟩) (.array ⟨[.boolean true]⟩) .null (.boolean true) ⟨["0"]⟩ (by decide) (by decide)
  dsimp only at this
  rw [ite_eq_right (by decide), ite_eq_right (by decide), List.map_toArray] at this
  cases this

end ExactJSON
