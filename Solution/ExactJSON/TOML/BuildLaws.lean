module

public import Solution.ExactJSON.TOML.TableLaws
public import ExactJSON.ValueLaws
public import ExactJSON.NumberText
public import Solution.ExactJSON.TextReader

/-!
What the operations of `build` keep, and how deep they make the table, by `ExactTOML.Grammar` alone.

They keep the keys of each table distinct, and whatever holds of the values put in it (`step_wf`). They make the table
no shallower (`step_mono`), and as deep as what they put in it: a key/value pair as deep as the tables that hold it, its
names and its value (`put_lower`, `within_lower`), and a header's table as deep as the tables that its names go
through (`underHeader_path`, `pathDepth_le`). So a text nested deeper than a bound shows it where it goes past the
bound, which is where the reader refuses it.

And the table that `build` gives has no null in it when the values put in it have none (`Text.clean`).
-/

public section

namespace ExactJSON.TOML

/-! ### Depth of members -/

theorem itemsDepth_append (l₁ l₂ : List Value) : itemsDepth (l₁ ++ l₂) = max (itemsDepth l₁) (itemsDepth l₂) := by
  induction l₁ with
  | nil => simp [itemsDepth]
  | cons v l ih => simp [itemsDepth, ih, Nat.max_assoc]

/-- The depth of the values of the members `ms`: that of their table, less one, when their keys are distinct
(`depth_table`). -/
def tableDepth (ms : List (String × Node)) : Nat := itemsDepth (ms.map (·.2.toValue))

theorem tableDepth_append (ms : List (String × Node)) (k : String) (n : Node) :
    tableDepth (ms ++ [(k, n)]) = max (tableDepth ms) n.toValue.depth := by
  simp [tableDepth, itemsDepth_append, itemsDepth]

theorem le_tableDepth {ms : List (String × Node)} {p : String × Node} (h : p ∈ ms) :
    p.2.toValue.depth ≤ tableDepth ms :=
  le_itemsDepth (List.mem_map.mpr ⟨p, h, rfl⟩)

theorem tableDepth_le {ms : List (String × Node)} {X : Nat} (h : ∀ p ∈ ms, p.2.toValue.depth ≤ X) :
    tableDepth ms ≤ X :=
  itemsDepth_le fun _ hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h p hp

theorem pairwise_lt_mergeSort {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ((l.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.1)).Pairwise (· < ·) := by
  have hs := List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) l
  have hnd := ((List.mergeSort_perm l fun a b => decide (a.1 ≤ b.1)).map (·.1)).nodup_iff.mpr h
  rw [List.Nodup, List.pairwise_map] at hnd
  rw [List.pairwise_map]
  exact (hs.and hnd).imp fun hab => Std.lt_of_le_of_ne (of_decide_eq_true hab.1) hab.2

/-- The table of members holds some of them. -/
theorem tableOf_subset (l : List (String × Value)) : ∃ t, Value.tableOf l = .table t ∧ ∀ m ∈ t.toList, m ∈ l :=
  ⟨_, rfl, fun _ hm => (List.mergeSort_perm l _).subset ((Members.toList_ofSorted_sublist _).subset hm)⟩

/-- The table of members whose keys are distinct holds them all. -/
theorem tableOf_perm {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ∃ t, Value.tableOf l = .table t ∧ t.toList.Perm l :=
  ⟨_, rfl, by rw [Members.toList_ofSorted_none (pairwise_lt_mergeSort h)]; exact List.mergeSort_perm _ _⟩

theorem mem_membersValue {ms : List (String × Node)} {m : String × Value} :
    m ∈ Node.membersValue ms ↔ ∃ p ∈ ms, (p.1, p.2.toValue) = m := by
  rw [membersValue_eq, List.mem_map]

theorem depth_tableOf_le (ms : List (String × Node)) :
    (Value.tableOf (Node.membersValue ms)).depth ≤ tableDepth ms + 1 := by
  obtain ⟨t, ht, hsub⟩ := tableOf_subset (Node.membersValue ms)
  rw [ht]
  show membersDepth t + 1 ≤ tableDepth ms + 1
  have := Members.depth_le t (n := tableDepth ms) fun m hm => by
    obtain ⟨p, hp, rfl⟩ := mem_membersValue.mp (hsub m hm)
    exact le_tableDepth hp
  omega

theorem depth_tableOf {ms : List (String × Node)} (hnd : (ms.map (·.1)).Nodup) :
    (Value.tableOf (Node.membersValue ms)).depth = tableDepth ms + 1 := by
  refine Nat.le_antisymm (depth_tableOf_le ms) ?_
  obtain ⟨t, ht, hperm⟩ := tableOf_perm (l := Node.membersValue ms) (by rw [membersValue_eq, List.map_map]; exact hnd)
  rw [ht]
  show tableDepth ms + 1 ≤ membersDepth t + 1
  have := tableDepth_le (ms := ms) (X := membersDepth t) fun p hp =>
    Members.le_depth t (p.1, p.2.toValue) (hperm.symm.subset (mem_membersValue.mpr ⟨p, hp, rfl⟩))
  omega

theorem mem_of_lookup {β : Type} {l : List (String × β)} {k : String} {b : β} (h : l.lookup k = some b) :
    (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem lookup_eq_none_iff {β : Type} {l : List (String × β)} {k : String} :
    l.lookup k = none ↔ ∀ p ∈ l, p.1 ≠ k := by
  refine ⟨fun h p hp hpk => ?_, lookup_eq_none⟩
  induction l with
  | nil => cases hp
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hak : k = a
    · subst hak
      simp [List.lookup] at h
    · have : (k == a) = false := by simpa using hak
      simp only [List.lookup, this] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hak hpk.symm
      · exact ih h hp

theorem le_tableDepth_of_lookup {ms : List (String × Node)} {k : String} {n : Node} (h : ms.lookup k = some n) :
    n.toValue.depth ≤ tableDepth ms :=
  le_tableDepth (p := (k, n)) (mem_of_lookup h)

theorem depth_table_le (kind : Kind) (ms : List (String × Node)) :
    (Node.table kind ms).toValue.depth ≤ tableDepth ms + 1 := by
  rw [Node.toValue]
  exact depth_tableOf_le ms

theorem depth_table {kind : Kind} {ms : List (String × Node)} (hnd : (ms.map (·.1)).Nodup) :
    (Node.table kind ms).toValue.depth = tableDepth ms + 1 := by
  rw [Node.toValue]
  exact depth_tableOf hnd

theorem depth_tables_ge {es : List (List (String × Node))} {e : List (String × Node)} (h : e ∈ es)
    (hnd : (e.map (·.1)).Nodup) : tableDepth e + 2 ≤ (Node.tables es).toValue.depth := by
  rw [Node.toValue]
  show tableDepth e + 2 ≤ itemsDepth (Node.elementsValue es).reverse + 1
  have hm : Value.tableOf (Node.membersValue e) ∈ (Node.elementsValue es).reverse := by
    rw [List.mem_reverse, elementsValue_eq]
    exact List.mem_map.mpr ⟨e, h, rfl⟩
  have := le_itemsDepth hm
  have := depth_tableOf hnd
  omega

theorem depth_tables_le {es : List (List (String × Node))} {X : Nat} (h : ∀ e ∈ es, tableDepth e + 1 ≤ X) :
    (Node.tables es).toValue.depth ≤ X + 1 := by
  rw [Node.toValue]
  show itemsDepth (Node.elementsValue es).reverse + 1 ≤ X + 1
  have : itemsDepth (Node.elementsValue es).reverse ≤ X := by
    apply itemsDepth_le
    intro x hx
    rw [List.mem_reverse, elementsValue_eq] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (depth_tableOf_le e) (h e he)
  omega

theorem depth_tables_mono {newest newest' : List (String × Node)} {older : List (List (String × Node))}
    (hnd : ∀ e ∈ newest' :: older, (e.map (·.1)).Nodup) (h : tableDepth newest ≤ tableDepth newest') :
    (Node.tables (newest :: older)).toValue.depth ≤ (Node.tables (newest' :: older)).toValue.depth := by
  have h1 := depth_tables_ge (es := newest' :: older) List.mem_cons_self (hnd _ List.mem_cons_self)
  have := depth_tables_le (es := newest :: older) (X := (Node.tables (newest' :: older)).toValue.depth - 1)
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · have := depth_tables_ge (es := newest' :: older) (List.mem_cons_of_mem _ he) (hnd _ (List.mem_cons_of_mem _ he))
        omega)
  omega

theorem depth_tables_cons {es : List (List (String × Node))} (hnd : ∀ e ∈ es, (e.map (·.1)).Nodup) :
    (Node.tables es).toValue.depth ≤ (Node.tables ([] :: es)).toValue.depth := by
  have h1 := depth_tables_ge (es := [] :: es) List.mem_cons_self List.nodup_nil
  have := depth_tables_le (es := es) (X := (Node.tables ([] :: es)).toValue.depth - 1)
    (fun e he => by
      have := depth_tables_ge (es := [] :: es) (List.mem_cons_of_mem _ he) (hnd e he)
      omega)
  omega

/-! ### Replacing a member -/

theorem lookup_replace {ms : List (String × Node)} {k : String} {n : Node} (h : ms.lookup k = some n) (n' : Node) :
    (replace ms k n').lookup k = some n' := by
  induction ms with
  | nil => cases h
  | cons p ms ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      simp [replace]
    · have : (k == a) = false := by simpa using fun e => hak e.symm
      simp only [List.lookup, this] at h
      simp only [replace, List.map_cons, hak, ite_false, List.lookup, this]
      exact ih h

theorem lookup_append_none {ms : List (String × Node)} {k : String} (h : ms.lookup k = none) (n : Node) :
    (ms ++ [(k, n)]).lookup k = some n := by
  induction ms with
  | nil => simp
  | cons p ms ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : k = a
    · subst hak
      simp [List.lookup] at h
    · have : (k == a) = false := by simpa using hak
      simp only [List.lookup, this] at h
      simp only [List.cons_append, List.lookup, this]
      exact ih h

theorem keys_replace (ms : List (String × Node)) (k : String) (n : Node) :
    (replace ms k n).map (·.1) = ms.map (·.1) := by
  rw [replace, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp]
  split <;> simp_all

theorem tableDepth_replace_ge {ms : List (String × Node)} {k : String} {n : Node} (h : ms.lookup k = some n)
    (n' : Node) : n'.toValue.depth ≤ tableDepth (replace ms k n') :=
  le_tableDepth_of_lookup (lookup_replace h n')

theorem tableDepth_replace_mono {ms : List (String × Node)} {k : String} {n₀ n : Node}
    (hnd : (ms.map (·.1)).Nodup) (hk : ms.lookup k = some n₀) (hd : n₀.toValue.depth ≤ n.toValue.depth) :
    tableDepth ms ≤ tableDepth (replace ms k n) := by
  apply tableDepth_le
  intro p hp
  by_cases hpk : p.1 = k
  · have := eq_of_mem_of_key hnd hp (mem_of_lookup hk) hpk
    subst this
    exact Nat.le_trans hd (tableDepth_replace_ge hk n)
  · apply le_tableDepth (p := p)
    rw [replace]
    exact List.mem_map.mpr ⟨p, hp, by simp [hpk]⟩

/-! ### Distinct keys -/

/-- Every table in the node has its keys once each, and every value in it satisfies `P`. -/
inductive NodeWf (P : Value → Prop) : Node → Prop
  | value {v : Value} : P v → NodeWf P (.value v)
  | table {kind : Kind} {ms : List (String × Node)} :
      (ms.map (·.1)).Nodup → (∀ p ∈ ms, NodeWf P p.2) → NodeWf P (.table kind ms)
  | tables {es : List (List (String × Node))} :
      (∀ e ∈ es, (e.map (·.1)).Nodup) → (∀ e ∈ es, ∀ p ∈ e, NodeWf P p.2) → NodeWf P (.tables es)

/-- The members have their keys once each, and every table in them does too, and every value in them satisfies
`P`. -/
def MembersWf (P : Value → Prop) (ms : List (String × Node)) : Prop :=
  (ms.map (·.1)).Nodup ∧ ∀ p ∈ ms, NodeWf P p.2

theorem MembersWf.nil {P : Value → Prop} : MembersWf P [] := ⟨by simp, by simp⟩

theorem MembersWf.nodup {P : Value → Prop} {ms : List (String × Node)} (h : MembersWf P ms) : (ms.map (·.1)).Nodup :=
  h.1

theorem MembersWf.append {P : Value → Prop} {ms : List (String × Node)} {k : String} {n : Node}
    (h : MembersWf P ms) (hk : ms.lookup k = none) (hn : NodeWf P n) : MembersWf P (ms ++ [(k, n)]) := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨h.1, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact lookup_eq_none_iff.mp hk q hq
  · rcases List.mem_append.mp hp with hp | hp
    · exact h.2 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact hn

theorem MembersWf.replace {P : Value → Prop} {ms : List (String × Node)} {k : String} {n : Node}
    (h : MembersWf P ms) (hn : NodeWf P n) : MembersWf P (replace ms k n) := by
  refine ⟨by rw [keys_replace]; exact h.1, fun p hp => ?_⟩
  rw [TOML.replace] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  split
  · exact hn
  · exact h.2 q hq

theorem MembersWf.lookup {P : Value → Prop} {ms : List (String × Node)} {k : String} {n : Node}
    (h : MembersWf P ms) (hk : ms.lookup k = some n) : NodeWf P n :=
  h.2 (k, n) (mem_of_lookup hk)

theorem NodeWf.members {P : Value → Prop} {kind : Kind} {ms : List (String × Node)}
    (h : NodeWf P (.table kind ms)) : MembersWf P ms := by
  cases h with
  | table hnd hmem => exact ⟨hnd, hmem⟩

theorem NodeWf.newest {P : Value → Prop} {newest : List (String × Node)} {older : List (List (String × Node))}
    (h : NodeWf P (.tables (newest :: older))) : MembersWf P newest := by
  cases h with
  | tables hnd hmem => exact ⟨hnd _ List.mem_cons_self, hmem _ List.mem_cons_self⟩

theorem NodeWf.tables_cons {P : Value → Prop} {newest newest' : List (String × Node)}
    {older : List (List (String × Node))} (h : NodeWf P (.tables (newest :: older))) (h' : MembersWf P newest') :
    NodeWf P (.tables (newest' :: older)) := by
  cases h with
  | tables hnd hmem =>
    refine .tables (fun e he => ?_) (fun e he => ?_)
    · rcases List.mem_cons.mp he with rfl | he
      · exact h'.1
      · exact hnd e (List.mem_cons_of_mem _ he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact h'.2
      · exact hmem e (List.mem_cons_of_mem _ he)

theorem NodeWf.tables_new {P : Value → Prop} {es : List (List (String × Node))} (h : NodeWf P (.tables es)) :
    NodeWf P (.tables ([] :: es)) := by
  cases h with
  | tables hnd hmem =>
    refine .tables (fun e he => ?_) (fun e he => ?_)
    · rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact hnd e he
    · rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact hmem e he

theorem NodeWf.tables_nodup {P : Value → Prop} {es : List (List (String × Node))} (h : NodeWf P (.tables es)) :
    ∀ e ∈ es, (e.map (·.1)).Nodup := by
  cases h with
  | tables hnd _ => exact hnd

theorem Tree.Good.wf : ∀ {t : Tree}, Tree.Good t → NodeWf (fun _ => True) t.abs := by
  intro t h
  induction h with
  | value v => exact .value trivial
  | @table kind ms ix hidx hmem ih =>
    rw [abs_table]
    refine .table ?_ ?_
    · rw [absM_eq, List.map_map]
      exact hidx.nodup
    · intro p hp
      rw [absM_eq] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ih q hq
  | @tables es hidx hmem ih =>
    rw [abs_tables]
    refine .tables ?_ ?_
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rw [absM_eq, List.map_map]
      exact (hidx e' he').nodup
    · intro e he p hp
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rw [absM_eq] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ih e' he' q hq

theorem TableGood.wf {ms : Array (String × Tree)} {ix : Index} (h : TableGood ms ix) :
    MembersWf (fun _ => True) (absM ms) := by
  obtain ⟨hidx, hgood⟩ := h
  refine ⟨?_, fun p hp => ?_⟩
  · rw [absM_eq, List.map_map]
    exact hidx.nodup
  · rw [absM_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hgood q hq).wf

/-! ### Putting a key/value pair -/

theorem put_wf {P : Value → Prop} {n : Nat} {v : Value} (hv : P v) :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, MembersWf P ms → put n ms ks v = some ms' →
      MembersWf P ms'
  | [], ms, ms', _, h => by simp [put] at h
  | [k], ms, ms', hw, h => by
    simp only [put] at h
    split at h
    · cases h
    · rename_i hk
      cases h
      have hk' : ms.lookup k = none := by
        cases h' : ms.lookup k with
        | none => rfl
        | some _ => simp [h'] at hk
      exact hw.append hk' (.value hv)
  | k :: k' :: ks, ms, ms', hw, h => by
    rw [put.eq_3 _ _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · rename_i hk
      obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := put_wf hv MembersWf.nil hi
      exact hw.append hk (.table this.1 this.2)
    · rename_i m inner hk
      split at h
      · obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
        have := put_wf hv (hw.lookup hk).members hi
        exact hw.replace (.table this.1 this.2)
      · cases h
    · cases h

theorem put_mono {n : Nat} {v : Value} :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, MembersWf (fun _ => True) ms → put n ms ks v = some ms' →
      tableDepth ms ≤ tableDepth ms'
  | [], ms, ms', _, h => by simp [put] at h
  | [k], ms, ms', hw, h => by
    simp only [put] at h
    split at h
    · cases h
    · cases h
      rw [tableDepth_append]
      exact Nat.le_max_left _ _
  | k :: k' :: ks, ms, ms', hw, h => by
    rw [put.eq_3 _ _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [tableDepth_append]
      exact Nat.le_max_left _ _
    · rename_i m inner hk
      split at h
      · obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
        have := put_mono (hw.lookup hk).members hi
        apply tableDepth_replace_mono hw.1 hk
        rw [depth_table (hw.lookup hk).members.1, depth_table (put_wf trivial (hw.lookup hk).members hi).1]
        omega
      · cases h
    · cases h

theorem put_lower {n : Nat} {v : Value} :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, MembersWf (fun _ => True) ms → put n ms ks v = some ms' →
      ks.length + v.depth ≤ tableDepth ms' + 1
  | [], ms, ms', _, h => by simp [put] at h
  | [k], ms, ms', _, h => by
    simp only [put] at h
    split at h
    · cases h
    · cases h
      rw [tableDepth_append]
      have : (Node.value v).toValue.depth = v.depth := rfl
      simp only [List.length_cons, List.length_nil]
      omega
  | k :: k' :: ks, ms, ms', hw, h => by
    rw [put.eq_3 _ _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := put_lower MembersWf.nil hi
      rw [tableDepth_append, depth_table (put_wf (P := fun _ => True) trivial MembersWf.nil hi).1]
      simp only [List.length_cons] at this ⊢
      omega
    · rename_i m inner hk
      split at h
      · obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
        have := put_lower (hw.lookup hk).members hi
        have := tableDepth_replace_ge hk (.table (.dotted n) inner')
        rw [depth_table (put_wf trivial (hw.lookup hk).members hi).1] at this
        simp only [List.length_cons] at *
        omega
      · cases h
    · cases h

/-! ### The tables that names go through -/

theorem pathDepth_le {P : Value → Prop} : ∀ (c : List String) {ms : List (String × Node)}, MembersWf P ms →
    pathDepth c ms ≤ tableDepth ms
  | [], _, _ => Nat.zero_le _
  | k :: ks, ms, hw => by
    rw [pathDepth]
    split
    · rename_i kind inner hk
      have h1 := pathDepth_le ks (hw.lookup hk).members
      have h2 := le_tableDepth_of_lookup hk
      rw [depth_table (hw.lookup hk).members.1] at h2
      omega
    · rename_i newest older hk
      have h1 := pathDepth_le ks (hw.lookup hk).newest
      have h2 := le_tableDepth_of_lookup hk
      have h3 := depth_tables_ge (es := newest :: older) List.mem_cons_self (hw.lookup hk).newest.1
      omega
    · exact Nat.zero_le _

theorem within_wf {P : Value → Prop} {f : List (String × Node) → Option (List (String × Node))}
    (hf : ∀ {inner inner' : List (String × Node)}, MembersWf P inner → f inner = some inner' → MembersWf P inner') :
    ∀ {c : List String} {ms ms' : List (String × Node)}, MembersWf P ms → within f c ms = some ms' →
      MembersWf P ms'
  | [], ms, ms', hw, h => hf hw h
  | k :: ks, ms, ms', hw, h => by
    rw [within] at h
    split at h
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := within_wf hf (hw.lookup hk).members hi
      exact hw.replace (.table this.1 this.2)
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have hwn := hw.lookup hk
      exact hw.replace (hwn.tables_cons (within_wf hf hwn.newest hi))
    · cases h

theorem within_mono {P : Value → Prop} {f : List (String × Node) → Option (List (String × Node))}
    (hfw : ∀ {inner inner' : List (String × Node)}, MembersWf P inner → f inner = some inner' → MembersWf P inner')
    (hf : ∀ {inner inner' : List (String × Node)}, MembersWf P inner → f inner = some inner' →
      tableDepth inner ≤ tableDepth inner') :
    ∀ {c : List String} {ms ms' : List (String × Node)}, MembersWf P ms → within f c ms = some ms' →
      tableDepth ms ≤ tableDepth ms'
  | [], ms, ms', hw, h => hf hw h
  | k :: ks, ms, ms', hw, h => by
    rw [within] at h
    split at h
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := within_mono hfw hf (hw.lookup hk).members hi
      apply tableDepth_replace_mono hw.1 hk
      rw [depth_table (hw.lookup hk).members.1, depth_table (within_wf hfw (hw.lookup hk).members hi).1]
      omega
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := within_mono hfw hf (hw.lookup hk).newest hi
      exact tableDepth_replace_mono hw.1 hk
        (depth_tables_mono ((hw.lookup hk).tables_cons (within_wf hfw (hw.lookup hk).newest hi)).tables_nodup this)
    · cases h

theorem within_lower {f : List (String × Node) → Option (List (String × Node))} {X : Nat}
    (hfw : ∀ {inner inner' : List (String × Node)}, MembersWf (fun _ => True) inner → f inner = some inner' →
      MembersWf (fun _ => True) inner')
    (hf : ∀ {inner inner' : List (String × Node)}, MembersWf (fun _ => True) inner → f inner = some inner' →
      X ≤ tableDepth inner') :
    ∀ {c : List String} {ms ms' : List (String × Node)}, MembersWf (fun _ => True) ms → within f c ms = some ms' →
      pathDepth c ms + X ≤ tableDepth ms'
  | [], ms, ms', hw, h => by
    rw [pathDepth]
    have := hf hw h
    omega
  | k :: ks, ms, ms', hw, h => by
    rw [within] at h
    rw [pathDepth]
    split at h
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := within_lower hfw hf (hw.lookup hk).members hi
      have h2 := tableDepth_replace_ge hk (.table kind inner')
      rw [depth_table (within_wf hfw (hw.lookup hk).members hi).1] at h2
      rw [hk]
      dsimp only
      omega
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := within_lower hfw hf (hw.lookup hk).newest hi
      have h2 := tableDepth_replace_ge hk (.tables (newest' :: older))
      have h3 := depth_tables_ge (es := newest' :: older) List.mem_cons_self
        (within_wf hfw (hw.lookup hk).newest hi).1
      rw [hk]
      dsimp only
      omega
    · cases h

theorem underHeader_wf {P : Value → Prop} {g : String → List (String × Node) → Option (List (String × Node))}
    (hg : ∀ {k : String} {inner inner' : List (String × Node)}, MembersWf P inner → g k inner = some inner' →
      MembersWf P inner') :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, MembersWf P ms → underHeader g ks ms = some ms' →
      MembersWf P ms'
  | [], ms, ms', _, h => by simp [underHeader] at h
  | [k], ms, ms', hw, h => hg hw h
  | k :: k' :: ks, ms, ms', hw, h => by
    rw [underHeader.eq_3 _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · rename_i hk
      obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_wf hg MembersWf.nil hi
      exact hw.append hk (.table this.1 this.2)
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_wf hg (hw.lookup hk).members hi
      exact hw.replace (.table this.1 this.2)
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have hwn := hw.lookup hk
      exact hw.replace (hwn.tables_cons (underHeader_wf hg hwn.newest hi))
    · cases h

theorem underHeader_mono {P : Value → Prop} {g : String → List (String × Node) → Option (List (String × Node))}
    (hgw : ∀ {k : String} {inner inner' : List (String × Node)}, MembersWf P inner → g k inner = some inner' →
      MembersWf P inner')
    (hg : ∀ {k : String} {inner inner' : List (String × Node)}, MembersWf P inner → g k inner = some inner' →
      tableDepth inner ≤ tableDepth inner') :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, MembersWf P ms → underHeader g ks ms = some ms' →
      tableDepth ms ≤ tableDepth ms'
  | [], ms, ms', _, h => by simp [underHeader] at h
  | [k], ms, ms', hw, h => hg hw h
  | k :: k' :: ks, ms, ms', hw, h => by
    rw [underHeader.eq_3 _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [tableDepth_append]
      exact Nat.le_max_left _ _
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_mono hgw hg (hw.lookup hk).members hi
      apply tableDepth_replace_mono hw.1 hk
      rw [depth_table (hw.lookup hk).members.1, depth_table (underHeader_wf hgw (hw.lookup hk).members hi).1]
      omega
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_mono hgw hg (hw.lookup hk).newest hi
      exact tableDepth_replace_mono hw.1 hk
        (depth_tables_mono ((hw.lookup hk).tables_cons (underHeader_wf hgw (hw.lookup hk).newest hi)).tables_nodup
          this)
    · cases h

theorem underHeader_path {g : String → List (String × Node) → Option (List (String × Node))}
    (hg : ∀ {k : String} {inner inner' : List (String × Node)}, g k inner = some inner' → 1 ≤ pathDepth [k] inner') :
    ∀ {ks : List String} {ms ms' : List (String × Node)}, underHeader g ks ms = some ms' →
      ks.length ≤ pathDepth ks ms'
  | [], ms, ms', h => by simp [underHeader] at h
  | [k], ms, ms', h => hg h
  | k :: k' :: ks, ms, ms', h => by
    rw [underHeader.eq_3 _ _ _ _ (List.cons_ne_nil _ _)] at h
    split at h
    · rename_i hk
      obtain ⟨inner, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_path hg hi
      rw [pathDepth, lookup_append_none hk]
      simp only [List.length_cons] at *
      omega
    · rename_i kind inner hk
      obtain ⟨inner', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_path hg hi
      rw [pathDepth, lookup_replace hk]
      simp only [List.length_cons] at *
      omega
    · rename_i newest older hk
      obtain ⟨newest', hi, rfl⟩ := Option.map_eq_some_iff.mp h
      have := underHeader_path hg hi
      rw [pathDepth, lookup_replace hk]
      simp only [List.length_cons] at *
      omega
    · cases h

theorem defineTable_wf {P : Value → Prop} {k : String} {ms ms' : List (String × Node)} (hw : MembersWf P ms)
    (h : defineTable k ms = some ms') : MembersWf P ms' := by
  rw [defineTable] at h
  split at h
  · rename_i hk
    cases h
    exact hw.append hk (.table (by simp) (by simp))
  · rename_i inner hk
    cases h
    exact hw.replace (.table (hw.lookup hk).members.1 (hw.lookup hk).members.2)
  · cases h

theorem defineTable_mono {P : Value → Prop} {k : String} {ms ms' : List (String × Node)} (hw : MembersWf P ms)
    (h : defineTable k ms = some ms') : tableDepth ms ≤ tableDepth ms' := by
  rw [defineTable] at h
  split at h
  · cases h
    rw [tableDepth_append]
    exact Nat.le_max_left _ _
  · rename_i inner hk
    cases h
    apply tableDepth_replace_mono hw.1 hk
    rw [depth_table (hw.lookup hk).members.1, depth_table (hw.lookup hk).members.1]
    exact Nat.le_refl _
  · cases h

theorem defineTable_path {k : String} {ms ms' : List (String × Node)} (h : defineTable k ms = some ms') :
    1 ≤ pathDepth [k] ms' := by
  rw [defineTable] at h
  split at h
  · rename_i hk
    cases h
    rw [pathDepth, lookup_append_none hk]
    simp [pathDepth]
  · rename_i inner hk
    cases h
    rw [pathDepth, lookup_replace hk]
    simp [pathDepth]
  · cases h

theorem appendTable_wf {P : Value → Prop} {k : String} {ms ms' : List (String × Node)} (hw : MembersWf P ms)
    (h : appendTable k ms = some ms') : MembersWf P ms' := by
  rw [appendTable] at h
  split at h
  · rename_i hk
    cases h
    exact hw.append hk (.tables (by simp) (by simp))
  · rename_i es hk
    cases h
    exact hw.replace (hw.lookup hk).tables_new
  · cases h

theorem appendTable_mono {P : Value → Prop} {k : String} {ms ms' : List (String × Node)} (hw : MembersWf P ms)
    (h : appendTable k ms = some ms') : tableDepth ms ≤ tableDepth ms' := by
  rw [appendTable] at h
  split at h
  · cases h
    rw [tableDepth_append]
    exact Nat.le_max_left _ _
  · rename_i es hk
    cases h
    exact tableDepth_replace_mono hw.1 hk (depth_tables_cons (hw.lookup hk).tables_nodup)
  · cases h

theorem appendTable_path {k : String} {ms ms' : List (String × Node)} (h : appendTable k ms = some ms') :
    1 ≤ pathDepth [k] ms' := by
  rw [appendTable] at h
  split at h
  · rename_i hk
    cases h
    rw [pathDepth, lookup_append_none hk]
    simp [pathDepth]
  · rename_i es hk
    cases h
    rw [pathDepth, lookup_replace hk]
    simp [pathDepth]
  · cases h

/-! ### Steps -/

theorem step_wf {P : Value → Prop} {st st' : State} {e : Expression} (he : ∀ k v, e = .keyval k v → P v)
    (hw : MembersWf P st.root) (h : st.step e = some st') : MembersWf P st'.root := by
  cases e with
  | keyval k v =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact within_wf (fun hw' h' => put_wf (he k v rfl) hw' h') hw hr
  | table k =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact underHeader_wf (fun hw' h' => defineTable_wf hw' h') hw hr
  | arrayTable k =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact underHeader_wf (fun hw' h' => appendTable_wf hw' h') hw hr

theorem step_mono {st st' : State} {e : Expression} (hw : MembersWf (fun _ => True) st.root)
    (h : st.step e = some st') : tableDepth st.root ≤ tableDepth st'.root := by
  cases e with
  | keyval k v =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact within_mono (fun hw' h' => put_wf trivial hw' h') (fun hw' h' => put_mono hw' h') hw hr
  | table k =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact underHeader_mono (fun hw' h' => defineTable_wf hw' h') (fun hw' h' => defineTable_mono hw' h') hw hr
  | arrayTable k =>
    obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact underHeader_mono (fun hw' h' => appendTable_wf hw' h') (fun hw' h' => appendTable_mono hw' h') hw hr

theorem foldlM_step_wf {P : Value → Prop} :
    ∀ {es : List Expression} {st st' : State}, (∀ k v, Expression.keyval k v ∈ es → P v) →
      MembersWf P st.root → es.foldlM State.step st = some st' → MembersWf P st'.root
  | [], st, st', _, hw, h => by
    cases h
    exact hw
  | e :: es, st, st', he, hw, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact foldlM_step_wf (fun k v hk => he k v (List.mem_cons_of_mem _ hk))
      (step_wf (fun k v hk => he k v (hk ▸ List.mem_cons_self)) hw h₁) h₂

theorem foldlM_step_mono :
    ∀ {es : List Expression} {st st' : State}, MembersWf (fun _ => True) st.root →
      es.foldlM State.step st = some st' → tableDepth st.root ≤ tableDepth st'.root
  | [], st, st', hw, h => by
    cases h
    exact Nat.le_refl _
  | e :: es, st, st', hw, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (step_mono hw h₁)
      (foldlM_step_mono (step_wf (fun _ _ _ => trivial) hw h₁) h₂)

/-! ### Inline tables -/

theorem foldlM_put_wf {P : Value → Prop} :
    ∀ {kvs : List (List String × Value)} {ms F : List (String × Node)}, (∀ kv ∈ kvs, P kv.2) → MembersWf P ms →
      kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) ms = some F → MembersWf P F
  | [], ms, F, _, hw, h => by
    cases h
    exact hw
  | kv :: kvs, ms, F, hp, hw, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨ms₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact foldlM_put_wf (fun kv hk => hp kv (List.mem_cons_of_mem _ hk))
      (put_wf (hp kv List.mem_cons_self) hw h₁) h₂

theorem foldlM_put_mono :
    ∀ {kvs : List (List String × Value)} {ms F : List (String × Node)}, MembersWf (fun _ => True) ms →
      kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) ms = some F → tableDepth ms ≤ tableDepth F
  | [], ms, F, hw, h => by
    cases h
    exact Nat.le_refl _
  | kv :: kvs, ms, F, hw, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨ms₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.le_trans (put_mono hw h₁) (foldlM_put_mono (put_wf trivial hw h₁) h₂)

theorem foldlM_put_lower :
    ∀ {kvs : List (List String × Value)} {ms F : List (String × Node)}, MembersWf (fun _ => True) ms →
      kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) ms = some F →
      ∀ kv ∈ kvs, kv.1.length + kv.2.depth ≤ tableDepth F + 1
  | [], ms, F, _, _ => by simp
  | kv :: kvs, ms, F, hw, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨ms₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    intro kv' hkv'
    rcases List.mem_cons.mp hkv' with rfl | hkv'
    · have := put_lower hw h₁
      have := foldlM_put_mono (put_wf trivial hw h₁) h₂
      omega
    · exact foldlM_put_lower (put_wf trivial hw h₁) h₂ kv' hkv'

theorem inlineTable_some {kvs : List (List String × Value)} {v : Value} (h : inlineTable kvs = some v) :
    ∃ F, kvs.foldlM (fun ms kv => put 0 ms kv.1 kv.2) [] = some F ∧ v = (Node.table .header F).toValue := by
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨F, hF, rfl⟩

theorem inlineTable_lower {kvs : List (List String × Value)} {v : Value} (h : inlineTable kvs = some v) :
    ∀ kv ∈ kvs, kv.1.length + kv.2.depth ≤ v.depth := by
  obtain ⟨F, hF, rfl⟩ := inlineTable_some h
  rw [depth_table (foldlM_put_wf (P := fun _ => True) (fun _ _ => trivial) MembersWf.nil hF).1]
  exact foldlM_put_lower MembersWf.nil hF

theorem inlineTable_depth {kvs : List (List String × Value)} {v : Value} (h : inlineTable kvs = some v) :
    1 ≤ v.depth := by
  obtain ⟨F, hF, rfl⟩ := inlineTable_some h
  rw [depth_table (foldlM_put_wf (P := fun _ => True) (fun _ _ => trivial) MembersWf.nil hF).1]
  omega

/-! ### The values that `build` gives -/

/-- No null is in the value. -/
abbrev Clean (v : Value) : Prop := noNull v = true

theorem itemsNoNull_iff (l : List Value) : itemsNoNull l = true ↔ ∀ v ∈ l, noNull v = true := by
  induction l with
  | nil => simp [itemsNoNull]
  | cons v rest ih => simp [itemsNoNull, ih]

theorem membersNoNull_iff {lo : Option String} : ∀ t : Members lo,
    membersNoNull t = true ↔ ∀ p ∈ t.toList, noNull p.2 = true
  | .nil => by simp [membersNoNull, Members.toList]
  | .cons _ _ _ rest => by simp [membersNoNull, Members.toList, membersNoNull_iff rest]

theorem clean_array {xs : List Value} : Clean (.array xs.toArray) ↔ ∀ x ∈ xs, Clean x :=
  itemsNoNull_iff xs

theorem clean_members {ms : List (String × Node)} (h : ∀ p ∈ ms, Clean p.2.toValue) :
    Clean (Value.tableOf (Node.membersValue ms)) := by
  obtain ⟨t, ht, hsub⟩ := tableOf_subset (Node.membersValue ms)
  rw [ht]
  refine (membersNoNull_iff t).mpr fun m hm => ?_
  obtain ⟨p, hp, rfl⟩ := mem_membersValue.mp (hsub m hm)
  exact h p hp

theorem NodeWf.clean : ∀ {n : Node}, NodeWf Clean n → Clean n.toValue := by
  intro n h
  induction h with
  | value hv => exact hv
  | @table kind ms hnd hmem ih =>
    rw [Node.toValue]
    exact clean_members ih
  | @tables es hnd hmem ih =>
    rw [Node.toValue]
    refine clean_array.mpr fun x hx => ?_
    rw [List.mem_reverse, elementsValue_eq] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact clean_members (ih e he)

theorem numberOf_clean (negative : Bool) (whole : List Char) (fraction : Option (List Char)) (exponent : Option Int) :
    Clean (Rfc8259.numberOf negative whole fraction exponent) := by
  cases fraction <;> cases exponent <;> rfl

theorem decimal?_clean {s r : List Char} {v : Value} (h : decimal? s = some (v, r)) : Clean v := by
  unfold decimal? at h
  cases h1 : unsignedDec? (sign s).2 with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨whole, r1⟩ := p
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i t
      cases h2 : digits? Char.isDigit t with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨fr, r2⟩ := q
        simp only [h2, Option.map_some, Option.bind_some] at h
        split at h
        · rename_i e t2
          split at h
          · cases h3 : digits? Char.isDigit (sign t2).2 with
            | none => simp [h3] at h
            | some q =>
              simp only [h3, Option.map_some, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact numberOf_clean _ _ _ _
          · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact numberOf_clean _ _ _ _
        · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact numberOf_clean _ _ _ _
    · split at h
      · rename_i e t2 _
        split at h
        · cases h3 : digits? Char.isDigit (sign t2).2 with
          | none => simp [h3] at h
          | some q =>
            simp only [h3, Option.map_some, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact numberOf_clean _ _ _ _
        · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact numberOf_clean _ _ _ _
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact numberOf_clean _ _ _ _

theorem prefixed?_clean {s r : List Char} {v : Value} (h : prefixed? s = some (v, r)) : Clean v := by
  unfold prefixed? at h
  split at h
  all_goals first
    | (obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.mp h
       cases hp
       rfl)
    | cases h

theorem scalar?_clean {s r : List Char} {v : Value} (h : scalar? s = some (v, r)) : Clean v := by
  unfold scalar? at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact prefixed?_clean h
      · exact decimal?_clean h

mutual

theorem Val.clean : ∀ {s : List Char} {v : Value} {r : List Char}, Val s v r → Clean v
  | _, _, _, .scalar h => scalar?_clean h
  | _, _, _, .array h => clean_array.mpr (Values.clean h)
  | _, _, _, .inlineTable h hv => by
    obtain ⟨F, hF, rfl⟩ := inlineTable_some hv
    have := foldlM_put_wf (KeyVals.clean h) MembersWf.nil hF
    exact NodeWf.clean (.table this.1 this.2)

theorem Values.clean : ∀ {s : List Char} {xs : List Value} {r : List Char}, Values s xs r → ∀ x ∈ xs, Clean x
  | _, _, _, .nil, _, hx => by cases hx
  | _, _, _, .last h _, _, hx => by
    rw [List.mem_singleton.mp hx]
    exact Val.clean h
  | _, _, _, .cons h _ hs, x, hx => by
    rcases List.mem_cons.mp hx with he | hx
    · rw [he]
      exact Val.clean h
    · exact Values.clean hs x hx

theorem KeyVals.clean : ∀ {s : List Char} {kvs : List (List String × Value)} {r : List Char}, KeyVals s kvs r →
    ∀ kv ∈ kvs, Clean kv.2
  | _, _, _, .nil, _, hkv => by cases hkv
  | _, _, _, .last h _, _, hkv => by
    rw [List.mem_singleton.mp hkv]
    exact KeyVal.clean h
  | _, _, _, .cons h _ hs, kv, hkv => by
    rcases List.mem_cons.mp hkv with he | hkv
    · rw [he]
      exact KeyVal.clean h
    · exact KeyVals.clean hs kv hkv

theorem KeyVal.clean : ∀ {s : List Char} {kv : List String × Value} {r : List Char}, KeyVal s kv r → Clean kv.2
  | _, _, _, .mk _ _ h => Val.clean h

end

theorem Expressions.clean {s : List Char} {es : List Expression} (h : Expressions s es) :
    ∀ k v, Expression.keyval k v ∈ es → Clean v := by
  induction h with
  | nil => simp
  | blank _ _ _ ih => exact ih
  | keyval hkv _ _ ih =>
    intro k v hk
    rcases List.mem_cons.mp hk with he | hk
    · cases he
      exact KeyVal.clean hkv
    · exact ih k v hk
  | table _ _ _ _ _ ih =>
    intro k v hk
    rcases List.mem_cons.mp hk with he | hk
    · cases he
    · exact ih k v hk
  | arrayTable _ _ _ _ _ ih =>
    intro k v hk
    rcases List.mem_cons.mp hk with he | hk
    · cases he
    · exact ih k v hk

/-! ### What `build` gives -/

theorem build_some {es : List Expression} {v : Value} (h : build es = some v) :
    ∃ st, es.foldlM State.step ⟨[], [], 0⟩ = some st ∧ v = (Node.table .header st.root).toValue := by
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨st, hst, rfl⟩

/-- A TOML text holds a table with no null in it. -/
theorem Text.clean {cs : List Char} {v : Value} (h : Text cs v) : (∃ ms, v = .table ms) ∧ noNull v = true := by
  obtain ⟨es, hes, hb⟩ := h
  obtain ⟨st, hst, rfl⟩ := build_some hb
  have hw := foldlM_step_wf (P := Clean) hes.clean MembersWf.nil hst
  exact ⟨⟨_, rfl⟩, NodeWf.clean (.table hw.1 hw.2)⟩

end ExactJSON.TOML

end
