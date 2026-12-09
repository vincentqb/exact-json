module

public import ExactJSONPatch.Spec
public import ExactJSON.ValueLaws
public import ExactJSON.PartLaws

/-!
A table is known by its lookups: two tables whose members have the same value at every key are the same table
(`Members.ext`), as each holds its members in key order, each key once. And the lookups of the tables that the
operations make are those of the lists they are made of: `Value.tableOf` keeps the first member of each key
(`get?_tableOf`), and `Value.keepWith` the members of the keys it keeps (`get?_keepWith`).
-/

public section

namespace ExactJSON

/-! ### Lookups in lists of members -/

theorem lookup_cons_ne {β : Type} {k k' : String} {v : β} {l : List (String × β)} (h : k ≠ k') :
    ((k', v) :: l).lookup k = l.lookup k := by
  simp only [List.lookup_cons, beq_false_of_ne h]

theorem lookup_cons {β : Type} (k k' : String) (v : β) (l : List (String × β)) :
    ((k', v) :: l).lookup k = if k = k' then some v else l.lookup k := by
  by_cases h : k = k'
  · subst h
    rw [List.lookup_cons_self, ite_eq_left rfl]
  · rw [lookup_cons_ne h, ite_eq_right h]

theorem lookup_eq_none_of {β : Type} {l : List (String × β)} {k : String} (h : ∀ m ∈ l, m.1 ≠ k) :
    l.lookup k = none :=
  List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun hk => h p hp hk.symm

theorem ne_of_lookup_eq_none {β : Type} {l : List (String × β)} {k : String} (h : l.lookup k = none) :
    ∀ m ∈ l, m.1 ≠ k := fun m hm hk => by
  have := List.lookup_eq_none_iff.mp h m hm
  simp [bne, hk] at this

theorem lookup_of_mem {β : Type} {l : List (String × β)} (hl : (l.map (·.1)).Nodup) {k : String} {v : β}
    (h : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases h
  | cons m l ih =>
    obtain ⟨k', v'⟩ := m
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hl
    rcases List.mem_cons.mp h with h | h
    · cases h
      simp
    · have hk : k ≠ k' := fun hk => hl.1 (k, v) h hk
      rw [lookup_cons_ne hk]
      exact ih hl.2 h

theorem mem_of_lookup {β : Type} {l : List (String × β)} {k : String} {v : β} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A key below every key of a list is not in it. -/
theorem lookup_eq_none_of_lt {β : Type} {l : List (String × β)} {k : String} (h : ∀ m ∈ l, k < m.1) :
    l.lookup k = none :=
  lookup_eq_none_of fun m hm hk => Std.lt_irrefl (hk ▸ h m hm)

/-- Lists of members whose keys strictly increase are the same when they have the same lookups. -/
theorem eq_of_lookup : ∀ {l₁ l₂ : List (String × Value)}, (l₁.map (·.1)).Pairwise (· < ·) →
    (l₂.map (·.1)).Pairwise (· < ·) → (∀ k, l₁.lookup k = l₂.lookup k) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], (k, v) :: _, _, _, h => by simpa using h k
  | (k, v) :: _, [], _, _, h => by simpa using h k
  | (k₁, v₁) :: r₁, (k₂, v₂) :: r₂, h₁, h₂, h => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at h₁ h₂
    have a₁ : ∀ m ∈ r₁, k₁ < m.1 := fun m hm => h₁.1 m.1 ⟨m, hm, rfl⟩
    have a₂ : ∀ m ∈ r₂, k₂ < m.1 := fun m hm => h₂.1 m.1 ⟨m, hm, rfl⟩
    have hk : k₁ = k₂ := by
      rcases Std.lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · have := h k₁
        rw [List.lookup_cons_self, lookup_cons_ne (Std.ne_of_lt hlt),
          lookup_eq_none_of_lt fun m hm => Std.lt_trans hlt (a₂ m hm)] at this
        cases this
      · exact heq
      · have := h k₂
        rw [List.lookup_cons_self, lookup_cons_ne (Std.ne_of_lt hgt),
          lookup_eq_none_of_lt fun m hm => Std.lt_trans hgt (a₁ m hm)] at this
        cases this
    subst hk
    have hv : v₁ = v₂ := by simpa using h k₁
    subst hv
    have hr : ∀ k, r₁.lookup k = r₂.lookup k := fun k => by
      by_cases hk : k = k₁
      · subst hk
        rw [lookup_eq_none_of_lt a₁, lookup_eq_none_of_lt a₂]
      · have := h k
        rwa [lookup_cons_ne hk, lookup_cons_ne hk] at this
    rw [eq_of_lookup h₁.2 h₂.2 hr]

/-! ### Tables by their lookups -/

/-- Two tables whose members have the same value at every key are the same. -/
theorem Members.ext {lo : Option String} {ms ns : Members lo} (h : ∀ k, ms.toList.lookup k = ns.toList.lookup k) :
    ms = ns :=
  Members.toList_inj (eq_of_lookup (Members.toList_sorted ms) (Members.toList_sorted ns) h)

theorem Members.lookup_of_mem {lo : Option String} (ms : Members lo) {m : String × Value} (h : m ∈ ms.toList) :
    ms.toList.lookup m.1 = some m.2 :=
  ExactJSON.lookup_of_mem (Members.toList_nodup ms) h

/-- `ofSorted` keeps, of a list sorted by key, the first member of each key above `lo`. -/
theorem lookup_ofSorted : ∀ {lo : Option String} {l : List (String × Value)}, l.Pairwise (fun a b => a.1 ≤ b.1) →
    ∀ k, (Members.ofSorted lo l).toList.lookup k = if lo.all (· < k) = true then l.lookup k else none
  | lo, [], _, k => by simp [Members.ofSorted, Members.toList]
  | lo, (k', v) :: rest, hl, k => by
    rw [List.pairwise_cons] at hl
    have hge : ∀ m ∈ rest, k' ≤ m.1 := hl.1
    unfold Members.ofSorted
    split
    · rename_i hlo
      rw [Members.toList, lookup_cons, lookup_ofSorted hl.2 k, lookup_cons]
      by_cases hk : k = k'
      · subst hk
        simp [hlo]
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hk' : k' < k
        · have : lo.all (· < k) = true := by
            cases lo with
            | none => rfl
            | some l => simpa using Std.lt_trans (by simpa using hlo) hk'
          simp [hk', this]
        · have hlt : k < k' := Std.lt_of_le_of_ne (Std.not_lt.mp hk') hk
          rw [lookup_eq_none_of_lt fun m hm => Std.lt_of_lt_of_le hlt (hge m hm)]
          simp [hk']
    · rename_i hlo
      rw [lookup_ofSorted hl.2 k, lookup_cons]
      by_cases hk : k = k'
      · subst hk
        simp [hlo]
      · rw [ite_eq_right hk]

/-- Sorting by key keeps the first member of each key first among those of its key. -/
theorem lookup_mergeSort : ∀ (l : List (String × Value)) (k : String),
    (l.mergeSort fun a b => decide (a.1 ≤ b.1)).lookup k = l.lookup k
  | [], _ => by simp
  | m :: l, k => by
    obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons (le := fun a b : String × Value => decide (a.1 ≤ b.1))
      (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
        · simp [h]
        · simp [h]) m l
    have ih := lookup_mergeSort l k
    rw [h₂] at ih
    have hlt : ∀ b ∈ l₁, b.1 < m.1 := fun b hb => by
      have := h₃ b hb
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact Std.not_le.mp this
    obtain ⟨k', v⟩ := m
    rw [h₁, List.lookup_append, lookup_cons]
    by_cases hk : k = k'
    · subst hk
      rw [lookup_eq_none_of fun b hb hbk => Std.lt_irrefl (hbk ▸ hlt b hb)]
      simp
    · rw [ite_eq_right hk, ← List.lookup_append, ih, lookup_cons, ite_eq_right hk]

/-- `tableOf` keeps the first member of each key. -/
theorem get?_tableOf (l : List (String × Value)) (k : String) : (Value.tableOf l).get? k = l.lookup k := by
  have hs : (l.mergeSort fun a b => decide (a.1 ≤ b.1)).Pairwise (fun a b => a.1 ≤ b.1) :=
    (List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
      (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
        · simp [h]
        · simp [h]) l).imp fun h => of_decide_eq_true h
  show (Members.ofSorted none _).toList.lookup k = _
  rw [lookup_ofSorted hs k, lookup_mergeSort]
  rfl

theorem tableOf_eq {l : List (String × Value)} {ms : Members none} (h : ∀ k, l.lookup k = ms.toList.lookup k) :
    Value.tableOf l = .table ms := by
  obtain ⟨ns, hns⟩ : ∃ ns, Value.tableOf l = .table ns := ⟨_, rfl⟩
  have : ns = ms := Members.ext fun k => by
    have := get?_tableOf l k
    rw [hns] at this
    exact this.trans (h k)
  rw [hns, this]

theorem table_eq_iff {ms ns : Members none} :
    Value.table ms = .table ns ↔ ∀ k, ms.toList.lookup k = ns.toList.lookup k :=
  ⟨fun h => by cases h; exact fun _ => rfl, fun h => by rw [Members.ext h]⟩

/-! ### Views -/

theorem lookup_map_id {keys : List String} {k : String} :
    (keys.map fun k => (k, (id : Value → Value))).lookup k = if k ∈ keys then some id else none := by
  induction keys with
  | nil => simp
  | cons j keys ih =>
    rw [List.map_cons, lookup_cons, ih]
    by_cases hj : k = j
    · subst hj; simp
    · simp [hj]

theorem get?_keepWith (keys : List String) (ms : Members none) (k : String) :
    (Value.keepWith (keys.map fun k => (k, id)) (.table ms)).get? k =
      if k ∈ keys then ms.toList.lookup k else none := by
  show (Members.ofSorted none _).toList.lookup k = _
  rw [Value.keepWith_members]
  generalize ms.toList = l
  induction l with
  | nil => simp
  | cons m l ih =>
    obtain ⟨k', v⟩ := m
    simp only [List.filterMap_cons, lookup_map_id] at ih ⊢
    by_cases hk' : k' ∈ keys
    · simp only [hk', ite_true, Option.map_some, id]
      rw [lookup_cons, ih, lookup_cons]
      by_cases hk : k = k'
      · subst hk; simp [hk']
      · simp [hk]
    · simp only [hk', ite_false, Option.map_none]
      rw [ih, lookup_cons]
      by_cases hk : k = k'
      · subst hk; simp [hk']
      · simp [hk]

end ExactJSON
