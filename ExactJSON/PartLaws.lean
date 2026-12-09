module

public import ExactJSON.ValueLaws

public section

namespace ExactJSON

mutual

theorem Value.Part.refl : ∀ v : Value, v.Part v
  | .null => .null
  | .string s => .string s
  | .integer n => .integer n
  | .decimal d => .decimal d
  | .boolean b => .boolean b
  | .array ⟨xs⟩ => .array (ItemsPart.refl xs)
  | .table ms => .table (MembersPart.refl ms)

theorem ItemsPart.refl : ∀ xs : List Value, ItemsPart xs xs
  | [] => .nil
  | x :: xs => .cons (Value.Part.refl x) (ItemsPart.refl xs)

theorem MembersPart.refl {lo : Option String} : ∀ ms : Members lo, MembersPart ms.toList ms.toList
  | .nil => .nil
  | .cons _ _ v ms => .keep (Value.Part.refl v) (MembersPart.refl ms)

end

mutual

theorem Value.Part.trans : ∀ {u v w : Value}, u.Part v → v.Part w → u.Part w
  | _, _, _, .null, .null => .null
  | _, _, _, .string _, .string s => .string s
  | _, _, _, .integer _, .integer n => .integer n
  | _, _, _, .decimal _, .decimal d => .decimal d
  | _, _, _, .boolean _, .boolean b => .boolean b
  | _, _, _, .array h, .array h' => .array (ItemsPart.trans h h')
  | _, _, _, .table h, .table h' => .table (MembersPart.trans h h')

theorem ItemsPart.trans : ∀ {xs ys zs : List Value}, ItemsPart xs ys → ItemsPart ys zs → ItemsPart xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' => .cons (Value.Part.trans h h') (ItemsPart.trans t t')

theorem MembersPart.trans : ∀ {ms ns ps : List (String × Value)},
    MembersPart ms ns → MembersPart ns ps → MembersPart ms ps
  | _, _, _, h, .drop h' => .drop (MembersPart.trans h h')
  | _, _, _, .keep h t, .keep h' t' => .keep (Value.Part.trans h h') (MembersPart.trans t t')
  | _, _, _, .drop t, .keep _ t' => .drop (MembersPart.trans t t')
  | _, _, _, .nil, .nil => .nil

end

theorem MembersPart.length_le : ∀ {ms ns : List (String × Value)}, MembersPart ms ns → ms.length ≤ ns.length
  | _, _, .nil => Nat.le_refl 0
  | _, _, .keep _ t => Nat.succ_le_succ t.length_le
  | _, _, .drop t => Nat.le_succ_of_le t.length_le

mutual

/-- A part of a value that the value is a part of is the value: a part keeps or drops members, and only dropping
none gives a part back. -/
theorem Value.Part.antisymm : ∀ {v w : Value}, v.Part w → w.Part v → v = w
  | _, _, .null, _ => rfl
  | _, _, .string _, _ => rfl
  | _, _, .integer _, _ => rfl
  | _, _, .decimal _, _ => rfl
  | _, _, .boolean _, _ => rfl
  | _, _, .array h, .array h' => by rw [ItemsPart.antisymm h h']
  | _, _, .table h, .table h' => by rw [Members.toList_inj (MembersPart.antisymm h h')]

theorem ItemsPart.antisymm : ∀ {xs ys : List Value}, ItemsPart xs ys → ItemsPart ys xs → xs = ys
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, .cons h' t' => by rw [Value.Part.antisymm h h', ItemsPart.antisymm t t']

theorem MembersPart.antisymm : ∀ {ms ns : List (String × Value)}, MembersPart ms ns → MembersPart ns ms → ms = ns
  | _, _, .nil, _ => rfl
  | _, _, .keep h t, .keep h' t' => by rw [Value.Part.antisymm h h', MembersPart.antisymm t t']
  | _, _, .keep _ t, .drop t' => absurd (Nat.le_trans t'.length_le t.length_le) (by simp)
  | _, _, .drop t, h' => absurd (Nat.le_trans h'.length_le t.length_le) (by simp)

end

theorem Value.Part.null_iff {v w : Value} (h : v.Part w) : v = .null ↔ w = .null := by
  cases h <;> simp

private theorem lookup_mem {k : String} {f : Value → Value} :
    ∀ {keys : List (String × (Value → Value))}, List.lookup k keys = some f → (k, f) ∈ keys
  | (k', f') :: keys, h => by
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [List.lookup, beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem filterMap_part {keys : List (String × (Value → Value))} (h : ∀ p ∈ keys, ∀ u, (p.2 u).Part u) :
    ∀ ms : List (String × Value),
      MembersPart (ms.filterMap fun (k, v) => (List.lookup k keys).map fun f => (k, f v)) ms
  | [] => .nil
  | (k, v) :: ms => by
    cases hl : List.lookup k keys with
    | none =>
      simp only [List.filterMap_cons, hl, Option.map_none]
      exact .drop (filterMap_part h ms)
    | some f =>
      simp only [List.filterMap_cons, hl, Option.map_some]
      exact .keep (h (k, f) (lookup_mem hl) v) (filterMap_part h ms)

/-- The members that a view keeps of a table are in key order, so the table it gives holds them as they are. -/
theorem Value.keepWith_members (keys : List (String × (Value → Value))) (ms : Members none) :
    (Members.ofSorted none (ms.toList.filterMap fun (k, v) => (List.lookup k keys).map fun f => (k, f v))).toList =
      ms.toList.filterMap fun (k, v) => (List.lookup k keys).map fun f => (k, f v) := by
  refine Members.toList_ofSorted_none ((Members.toList_sorted ms).sublist (filterMap_keys_sublist ?_ _))
  rintro ⟨k, v⟩ m h
  obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem Value.keepWith_part {keys : List (String × (Value → Value))} (h : ∀ p ∈ keys, ∀ u, (p.2 u).Part u)
    (w : Value) : (Value.keepWith keys w).Part w := by
  cases w with
  | table ms =>
    refine .table ?_
    rw [Value.keepWith_members]
    exact filterMap_part h ms.toList
  | _ => exact Value.Part.refl _

end ExactJSON
