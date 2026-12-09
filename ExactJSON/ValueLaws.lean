module

public import ExactJSON.Value

public section

namespace ExactJSON

namespace Members

theorem toList_above : ∀ {lo : Option String} (ms : Members lo), ∀ m ∈ ms.toList, lo.all (· < m.1) = true
  | _, .nil, _, hm => nomatch hm
  | lo, .cons k h v rest, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h
    · have hk : k < m.1 := by simpa using toList_above rest m hm
      cases lo with
      | none => rfl
      | some l => simpa using Std.lt_trans (by simpa using h) hk

/-- The keys of a table's members strictly increase. -/
theorem toList_sorted : ∀ {lo : Option String} (ms : Members lo), (ms.toList.map (·.1)).Pairwise (· < ·)
  | _, .nil => List.Pairwise.nil
  | _, .cons k _ _ rest => by
    simp only [toList, List.map_cons, List.pairwise_cons, List.mem_map]
    refine ⟨?_, toList_sorted rest⟩
    rintro _ ⟨m, hm, rfl⟩
    simpa using toList_above rest m hm

theorem toList_nodup {lo : Option String} (ms : Members lo) : (ms.toList.map (·.1)).Nodup :=
  (toList_sorted ms).imp Std.ne_of_lt

/-- The members of a list whose keys strictly increase from `lo` on are the list. -/
theorem toList_ofSorted : ∀ {lo : Option String} {l : List (String × Value)},
    (∀ m ∈ l, lo.all (· < m.1) = true) → (l.map (·.1)).Pairwise (· < ·) → (ofSorted lo l).toList = l
  | _, [], _, _ => rfl
  | _, (k, v) :: rest, hlo, hl => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hl
    simp only [ofSorted, hlo (k, v) List.mem_cons_self, dite_true, toList, List.cons.injEq, true_and]
    exact toList_ofSorted (fun m hm => by simpa using hl.1 m.1 ⟨m, hm, rfl⟩) hl.2

theorem ofSorted_toList : ∀ {lo : Option String} (ms : Members lo), ofSorted lo ms.toList = ms
  | _, .nil => rfl
  | _, .cons k h v rest => by simp only [toList, ofSorted, h, dite_true, ofSorted_toList rest]

theorem toList_inj {lo : Option String} {ms ns : Members lo} (h : ms.toList = ns.toList) : ms = ns := by
  rw [← ofSorted_toList ms, h, ofSorted_toList]

/-- The members that `ofSorted` keeps are some of those it is given, in their order. -/
theorem toList_ofSorted_sublist : ∀ {lo : Option String} (l : List (String × Value)), (ofSorted lo l).toList.Sublist l
  | _, [] => List.Sublist.slnil
  | lo, (k, v) :: rest => by
    unfold ofSorted
    split
    · exact (toList_ofSorted_sublist rest).cons_cons _
    · exact (toList_ofSorted_sublist rest).cons _

theorem toList_map (f : Value → Value) : ∀ {lo : Option String} (ms : Members lo),
    (ms.map f).toList = ms.toList.map fun m => (m.1, f m.2)
  | _, .nil => rfl
  | _, .cons k _ v rest => by simp [map, toList, toList_map f rest]

theorem sizeOf_lt_of_mem_toList {lo : Option String} : ∀ (ms : Members lo) {m : String × Value},
    m ∈ ms.toList → sizeOf m.2 < sizeOf ms
  | .nil, _, h => nomatch h
  | .cons _ _ _ rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
      omega
    · have := sizeOf_lt_of_mem_toList rest h
      simp
      omega

theorem le_depth : ∀ {lo : Option String} (ms : Members lo), ∀ m ∈ ms.toList, m.2.depth ≤ membersDepth ms
  | _, .nil, _, hm => nomatch hm
  | _, .cons _ _ v rest, m, hm => by
    simp only [membersDepth]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_depth rest m hm) (Nat.le_max_right _ _)

theorem depth_le : ∀ {lo : Option String} (ms : Members lo) {n : Nat}, (∀ m ∈ ms.toList, m.2.depth ≤ n) →
    membersDepth ms ≤ n
  | _, .nil, _, _ => Nat.zero_le _
  | _, .cons k _ v rest, _, h => by
    simp only [membersDepth]
    exact Nat.max_le.mpr ⟨h (k, v) List.mem_cons_self, depth_le rest fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

end Members

theorem itemsDepth_le {d : Nat} {xs : List Value} (h : ∀ x ∈ xs, x.depth ≤ d) : itemsDepth xs ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y xs ih =>
    simp only [itemsDepth]
    exact Nat.max_le.mpr ⟨h y List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem le_itemsDepth {xs : List Value} {x : Value} (h : x ∈ xs) : x.depth ≤ itemsDepth xs := by
  induction xs with
  | nil => cases h
  | cons y xs ih =>
    simp only [itemsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Two members of a list whose keys are distinct are the same member when their keys are. -/
theorem eq_of_mem_of_key {β : Type} {l : List (String × β)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b : String × β}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons x l ih =>
    intro a b ha hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact ih h.2 ha' hb' hab

/-- Mapping some members of a list to members at their keys keeps some of its keys, in their order. -/
theorem filterMap_keys_sublist {g : String × Value → Option (String × Value)}
    (hg : ∀ m m', g m = some m' → m'.1 = m.1) :
    ∀ l : List (String × Value), ((l.filterMap g).map (·.1)).Sublist (l.map (·.1))
  | [] => .slnil
  | m :: rest => by
    cases h : g m with
    | none =>
      rw [List.filterMap_cons_none h]
      exact (filterMap_keys_sublist hg rest).cons _
    | some m' =>
      rw [List.filterMap_cons_some h, List.map_cons, List.map_cons, hg m m' h]
      exact (filterMap_keys_sublist hg rest).cons_cons _

/-- A list whose keys strictly increase is sorted by `tableOf`'s order, so its table holds it as it is. -/
theorem mergeSort_keys {l : List (String × Value)} (h : (l.map (·.1)).Pairwise (· < ·)) :
    l.mergeSort (fun a b => decide (a.1 ≤ b.1)) = l :=
  List.mergeSort_of_pairwise ((List.pairwise_map.mp h).imp fun hab => decide_eq_true (Std.le_of_lt hab))

theorem Value.tableOf_sorted {l : List (String × Value)} (h : (l.map (·.1)).Pairwise (· < ·)) :
    Value.tableOf l = .table (Members.ofSorted none l) := by
  rw [Value.tableOf, mergeSort_keys h]

theorem Value.tableOf_toList (ms : Members none) : Value.tableOf ms.toList = .table ms := by
  rw [Value.tableOf_sorted (Members.toList_sorted ms), Members.ofSorted_toList]

/-- The members of a table built from a list whose keys strictly increase are the list. -/
theorem Members.toList_ofSorted_none {l : List (String × Value)} (h : (l.map (·.1)).Pairwise (· < ·)) :
    (Members.ofSorted none l).toList = l :=
  Members.toList_ofSorted (fun _ _ => rfl) h

end ExactJSON
