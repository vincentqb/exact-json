module

public import ExactYAML.Read
public import ExactYAML.Unique
public import ExactJSON.ValueLaws
public import ExactJSON.StreamLaws
meta import ExactJSON.Kill

/-!
The reader of `ExactYAML.Read` reads a text exactly when the text holds a value by the relations of
`ExactYAML.Grammar` within the bound on depth (`read_text`): what each of its functions reads holds by its relation,
and each reads whatever holds within the bound, as the one value that `ExactYAML.Unique` leaves.
-/

public section

namespace ExactJSON.YAML

/-! ### Options, tables and depth -/

theorem orElse_eq_some {α : Type} {a : Option α} {f : Unit → Option α} {x : α} (h : a.orElse f = some x) :
    a = some x ∨ (a = none ∧ f () = some x) := by
  cases a with
  | none => exact .inr ⟨rfl, h⟩
  | some y => exact .inl h

theorem isSome_orElse_left {α : Type} {a : Option α} {f : Unit → Option α} (h : a.isSome) :
    (a.orElse f).isSome := by
  cases a with
  | none => cases h
  | some => rfl

theorem isSome_orElse_right {α : Type} {a : Option α} {f : Unit → Option α} (h : (f ()).isSome) :
    (a.orElse f).isSome := by
  cases a with
  | none => exact h
  | some => rfl

private theorem mem_eq_of_key {l : List (String × Value)} (h : (l.map (·.1)).Nodup) :
    ∀ {a b : String × Value}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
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

private theorem pairwise_sortMembers (ms : List (String × Value)) :
    (Scan.sortMembers ms).Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [Scan.sortMembers_eq_mergeSort]
  exact (List.pairwise_mergeSort (le := fun a b : String × Value => decide (a.1 ≤ b.1))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases (Std.le_total : a.1 ≤ b.1 ∨ b.1 ≤ a.1) with h | h
      · simp [h]
      · simp [h]) ms).imp of_decide_eq_true

theorem sortMembers_perm (ms : List (String × Value)) : (Scan.sortMembers ms).Perm ms := by
  rw [Scan.sortMembers_eq_mergeSort]
  exact List.mergeSort_perm ms _

/-- The members in key order, with no key twice, are those that `sortMembers` gives. -/
theorem sortMembers_eq_of {ms sorted : List (String × Value)} (hperm : sorted.Perm ms)
    (hs : (sorted.map (·.1)).Pairwise (· < ·)) : Scan.sortMembers ms = sorted := by
  have hlt : sorted.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mp hs
  have hnd : (sorted.map (·.1)).Nodup := hs.imp Std.ne_of_lt
  refine List.Perm.eq_of_pairwise (le := fun a b : String × Value => a.1 ≤ b.1) (fun a b ha hb hab hba => ?_)
    (pairwise_sortMembers ms) (hlt.imp Std.le_of_lt) ((sortMembers_perm ms).trans hperm.symm)
  have ha' : a ∈ sorted := hperm.symm.subset ((sortMembers_perm ms).subset ha)
  exact mem_eq_of_key hnd ha' hb (Std.le_antisymm hab hba)

theorem table?_some {ms : List (String × Value)} {v : Value} (h : table? ms = some v) :
    ∃ sorted : List (String × Value), v = .table sorted.toArray ∧ sorted.Perm ms ∧
      (sorted.map (·.1)).Pairwise (· < ·) := by
  unfold table? at h
  split at h
  · rename_i hk
    simp only [Option.some.injEq] at h
    exact ⟨Scan.sortMembers ms, h.symm, sortMembers_perm ms, (keysIncrease_iff _).mp hk⟩
  · cases h

theorem table?_of {ms sorted : List (String × Value)} (hperm : sorted.Perm ms)
    (hs : (sorted.map (·.1)).Pairwise (· < ·)) : table? ms = some (.table sorted.toArray) := by
  unfold table?
  rw [sortMembers_eq_of hperm hs, ite_eq_left ((keysIncrease_iff _).mpr hs)]

theorem itemsDepth_le {d : Nat} : ∀ {xs : List Value}, (∀ x ∈ xs, x.depth ≤ d) → itemsDepth xs ≤ d
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [itemsDepth]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self, itemsDepth_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem membersDepth_le {d : Nat} : ∀ {ms : List (String × Value)}, (∀ m ∈ ms, m.2.depth ≤ d) → membersDepth ms ≤ d
  | [], _ => Nat.zero_le _
  | (k, x) :: ms, h => by
    simp only [membersDepth]
    exact Nat.max_le.mpr ⟨h (k, x) List.mem_cons_self, membersDepth_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem le_itemsDepth : ∀ {xs : List Value} {x : Value}, x ∈ xs → x.depth ≤ itemsDepth xs
  | y :: ys, x, h => by
    simp only [itemsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_itemsDepth h) (Nat.le_max_right _ _)

theorem le_membersDepth : ∀ {ms : List (String × Value)} {m : String × Value}, m ∈ ms → m.2.depth ≤ membersDepth ms
  | (k, y) :: ys, m, h => by
    simp only [membersDepth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_membersDepth h) (Nat.le_max_right _ _)

theorem depth_array_le {xs : List Value} {d : Nat} (h : ∀ x ∈ xs, x.depth ≤ d) :
    (Value.array xs.toArray).depth ≤ d + 1 := by
  show itemsDepth xs + 1 ≤ d + 1
  have := itemsDepth_le h
  omega

theorem depth_table_le {ms sorted : List (String × Value)} {d : Nat} (hp : sorted.Perm ms)
    (h : ∀ m ∈ ms, m.2.depth ≤ d) : (Value.table sorted.toArray).depth ≤ d + 1 := by
  show membersDepth sorted + 1 ≤ d + 1
  have := membersDepth_le (d := d) (ms := sorted) fun m hm => h m (hp.subset hm)
  omega

theorem depth_array_items {xs : List Value} {d : Nat} (h : (Value.array xs.toArray).depth ≤ d) :
    d ≠ 0 ∧ ∀ x ∈ xs, x.depth ≤ d - 1 := by
  change itemsDepth xs + 1 ≤ d at h
  exact ⟨by omega, fun x hx => by have := le_itemsDepth hx; omega⟩

theorem depth_table_members {ms sorted : List (String × Value)} {d : Nat} (hp : sorted.Perm ms)
    (h : (Value.table sorted.toArray).depth ≤ d) : d ≠ 0 ∧ ∀ m ∈ ms, m.2.depth ≤ d - 1 := by
  change membersDepth sorted + 1 ≤ d at h
  exact ⟨by omega, fun m hm => by have := le_membersDepth (hp.symm.subset hm); omega⟩

theorem numberOf_depth (negative : Bool) (whole : List Char) (fraction : Option (List Char)) (exponent : Option Int) :
    (Rfc8259.numberOf negative whole fraction exponent).depth = 0 := by
  unfold Rfc8259.numberOf
  split <;> rfl

theorem resolve_depth {t : List Char} {v : Value} (h : resolve t = some v) : v.depth = 0 := by
  unfold resolve at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h
  simp only [Option.some.injEq] at h
  subst h
  cases hb : based? t with
  | some x =>
    simp only [Option.some_or, Option.getD_some]
    unfold based? at hb
    split at hb <;> (try cases hb) <;>
      (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb; rfl)
  | none =>
    simp only [Option.none_or]
    cases hd : decimal? t with
    | none => rfl
    | some x =>
      simp only [Option.getD_some]
      dsimp only [decimal?] at hd
      split at hd
      · split at hd
        · cases hd
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
          exact numberOf_depth _ _ _ _
      · split at hd
        · cases hd
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
          exact numberOf_depth _ _ _ _

/-! ### Soundness: what the reader reads holds -/

theorem cons_depth {d : Nat} {x : Value} {xs : List Value} (hx : x.depth ≤ d) (hxs : ∀ y ∈ xs, y.depth ≤ d) :
    ∀ y ∈ x :: xs, y.depth ≤ d := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hxs y hy

theorem cons_depth₂ {d : Nat} {m : String × Value} {ms : List (String × Value)} (hm : m.2.depth ≤ d)
    (hms : ∀ y ∈ ms, y.2.depth ≤ d) : ∀ y ∈ m :: ms, y.2.depth ≤ d := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hm
  · exact hms y hy

mutual

theorem flowNode_sound {n : Int} {inFlow : Bool} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} {r : Rest s₀} (h : flowNode n inFlow d s₀ s hs = some (v, r)) :
    FlowNode n inFlow s v r.1 ∧ v.depth ≤ d := by
  unfold flowNode at h
  split at h
  · rename_i t _
    split at h
    · cases h
    · rename_i hd
      split at h
      · rename_i r' hsep
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.emptySequence (by rw [← sepF_eq]; exact hsep), by show 0 + 1 ≤ d; omega⟩
      · have hlt : (sepF n t).length < ('[' :: t).length := by
          have := sepF_length n t
          simp only [List.length_cons]
          omega
        obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨xs, hys, hE, hdx⟩ := flowEntries_sound he
        simp only [List.reverse_nil, List.nil_append] at hys
        subst hys
        exact ⟨.sequence (by rw [← sepF_eq]; exact hE), by have := depth_array_le hdx; omega⟩
  · rename_i t _
    split at h
    · cases h
    · rename_i hd
      split at h
      · rename_i r' hsep
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.emptyMapping (by rw [← sepF_eq]; exact hsep), by show 0 + 1 ≤ d; omega⟩
      · have hlt : (sepF n t).length < ('{' :: t).length := by
          have := sepF_length n t
          simp only [List.length_cons]
          omega
        obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v', ht, hv'⟩ := Option.map_eq_some_iff.mp hv
        simp only [Prod.mk.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        obtain ⟨ms, hys, hP, hdm⟩ := flowPairs_sound he
        simp only [List.reverse_nil, List.nil_append] at hys
        subst hys
        obtain ⟨sorted, rfl, hperm, hkeys⟩ := table?_some ht
        exact ⟨.mapping (by rw [← sepF_eq]; exact hP) hperm hkeys,
          by have := depth_table_le hperm hdm; omega⟩
  · rcases orElse_eq_some h with h | ⟨-, h⟩
    · split at h
      · rename_i t r' hq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.quoted (by rw [← quotedF?_eq]; exact hq), Nat.zero_le _⟩
      · cases h
    · split at h
      · rename_i t r' hp
        obtain ⟨v', hres, hv⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rw [resolveF_eq] at hres
        exact ⟨.plain (by rw [← plainF?_eq]; exact hp) hres, by rw [resolve_depth hres]; exact Nat.zero_le _⟩
      · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowEntries_sound {n : Int} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {acc ys : List Value} {r : Rest s₀} (h : flowEntries n d s₀ s hs acc = some (ys, r)) :
    ∃ xs, ys = acc.reverse ++ xs ∧ FlowEntries n s xs r.1 ∧ ∀ x ∈ xs, x.depth ≤ d := by
  unfold flowEntries at h
  split at h
  · cases h
  · rename_i x t ht hx
    obtain ⟨hN, hdx⟩ := flowNode_sound hx
    split at h
    · rename_i r' hsep
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[x], by simp, .last hN (by rw [← sepF_eq]; exact hsep), cons_depth hdx (by simp)⟩
    · rename_i u hsep
      split at h
      · rename_i r' hsep'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[x], by simp, .trailing hN (by rw [← sepF_eq]; exact hsep) (by rw [← sepF_eq]; exact hsep'),
          cons_depth hdx (by simp)⟩
      · have hlt : (sepF n u).length < s.length := by
          have := sepF_lt hsep
          have := sepF_length n u
          omega
        obtain ⟨xs, hys, hE, hdxs⟩ := flowEntries_sound h
        exact ⟨x :: xs, by simp [hys],
          .cons hN (by rw [← sepF_eq]; exact hsep) (by rw [← sepF_eq]; exact hE), cons_depth hdx hdxs⟩
    · cases h
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowPairs_sound {n : Int} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {acc ys : List (String × Value)} {r : Rest s₀} (h : flowPairs n d s₀ s hs acc = some (ys, r)) :
    ∃ ms, ys = acc.reverse ++ ms ∧ FlowPairs n s ms r.1 ∧ ∀ m ∈ ms, m.2.depth ≤ d := by
  unfold flowPairs at h
  split at h
  · cases h
  · rename_i m t ht hm
    obtain ⟨hN, hdm⟩ := flowPair_sound hm
    split at h
    · rename_i r' hsep
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[m], by simp, .last hN (by rw [← sepF_eq]; exact hsep), cons_depth₂ hdm (by simp)⟩
    · rename_i u hsep
      split at h
      · rename_i r' hsep'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[m], by simp, .trailing hN (by rw [← sepF_eq]; exact hsep) (by rw [← sepF_eq]; exact hsep'),
          cons_depth₂ hdm (by simp)⟩
      · have hlt : (sepF n u).length < s.length := by
          have := sepF_lt hsep
          have := sepF_length n u
          omega
        obtain ⟨ms, hys, hP, hdms⟩ := flowPairs_sound h
        exact ⟨m :: ms, by simp [hys],
          .cons hN (by rw [← sepF_eq]; exact hsep) (by rw [← sepF_eq]; exact hP), cons_depth₂ hdm hdms⟩
    · cases h
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowPair_sound {n : Int} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {m : String × Value} {r : Rest s₀} (h : flowPair n d s₀ s hs = some (m, r)) :
    FlowPair n s m r.1 ∧ m.2.depth ≤ d := by
  unfold flowPair at h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i t u hq
      split at h
      · rename_i w hsep
        have hlt : (sepF n w).length < s.length := by
          have := quotedF?_length hq
          have := sepF_lt hsep
          have := sepF_length n w
          omega
        obtain ⟨⟨v, r'⟩, hv, hm⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨hN, hd⟩ := flowNode_sound hv
        exact ⟨.quoted (by rw [← quotedF?_eq]; exact hq) (by rw [← sepF_eq]; exact hsep)
          (by rw [← sepF_eq]; exact hN), hd⟩
      · cases h
    · cases h
  · split at h
    · rename_i t u hp
      split at h
      · rename_i k hres
        split at h
        · rename_i w hsep
          split at h
          · cases h
          · rename_i hsafe
            split at h
            · rename_i x hx
              have hlt : x.length < s.length := by
                have := plainF?_length hp
                have := sepF_lt hsep
                have := separateF?_length hx
                omega
              obtain ⟨⟨v, r'⟩, hv, hm⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              obtain ⟨hN, hd⟩ := flowNode_sound hv
              exact ⟨.plain (by rw [← plainF?_eq]; exact hp) (by rw [← resolveF_eq]; exact hres)
                (by rw [← sepF_eq]; exact hsep) (by simpa using hsafe) (by rw [← separateF?_eq]; exact hx) hN, hd⟩
            · cases h
        · cases h
      · cases h
    · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem blockAfter_sound {n : Int} {out : Bool} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} {r : Rest s₀} (h : blockAfter n out d s₀ s hs = some (v, r)) :
    BlockAfter n out s v r.1 ∧ v.depth ≤ d := by
  unfold blockAfter at h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i hw
      rcases orElse_eq_some h with h | ⟨-, h⟩
      · split at h
        · rename_i t hd
          split at h
          · rename_i text r' hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.literal hw hd (by rw [← literalF?_eq]; exact hl), Nat.zero_le _⟩
          · cases h
        · cases h
      · have hlt : (s.dropWhile white).length < s.length := dropWhile_white_length hw
        dsimp only at h
        split at h
        · rename_i v' u hu hN
          obtain ⟨hF, hd⟩ := flowNode_sound hN
          split at h
          · rename_i w hr
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨?_, hd⟩
            show BlockAfter n out s v' (skipLines w)
            rw [skipLines_eq]
            exact .flow hw hF hr
          · cases h
        · cases h
    · cases h
  · split at h
    · rename_i t hr
      have hlt : (skipLines t).length ≤ s.length := by
        have := skipLines_length t
        have := restOfLine?_length_le hr
        omega
      obtain ⟨hL, hd⟩ := blockLines_sound h
      exact ⟨.lines hr (by rw [← skipLines_eq]; exact hL), hd⟩
    · cases h
termination_by (s.length, 2)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem blockLines_sound {n : Int} {out : Bool} {d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} {r : Rest s₀} (h : blockLines n out d s₀ s hs = some (v, r)) :
    BlockLines n out s v r.1 ∧ v.depth ≤ d := by
  unfold blockLines at h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i t hp
      split at h
      · rename_i text r' hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.literal hp (by rw [← literalF?_eq]; exact hl), Nat.zero_le _⟩
      · cases h
    · cases h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · by_cases hc : seqStart (s.drop (indentOf s)) = true ∧ n + (if out then 0 else 1) ≤ (indentOf s : Int) ∧ d ≠ 0
    · rw [ite_eq_left hc] at h
      have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
      obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨xs, hys, hS, hdx⟩ := seqFrom_sound he
      simp only [List.reverse_nil, List.nil_append] at hys
      subst hys
      exact ⟨.sequence hc.1 hc.2.1 hS, by have := depth_array_le hdx; omega⟩
    · rw [ite_eq_right hc] at h
      cases h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i hc
      have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
      obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v', ht, hv'⟩ := Option.map_eq_some_iff.mp hv
      simp only [Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain ⟨ms, hys, hM, hdm⟩ := mapFrom_sound he
      simp only [List.reverse_nil, List.nil_append] at hys
      subst hys
      obtain ⟨sorted, rfl, hperm, hkeys⟩ := table?_some ht
      exact ⟨.mapping hc.1 hM hperm hkeys, by have := depth_table_le hperm hdm; omega⟩
    · cases h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i t hp
      have hlt : t.length ≤ s.length := linePrefix?_length hp
      dsimp only at h
      split at h
      · rename_i v' u hu hN
        obtain ⟨hF, hd⟩ := flowNode_sound hN
        split at h
        · rename_i w hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, hd⟩
          show BlockLines n out s v' (skipLines w)
          rw [skipLines_eq]
          exact .flow hp hF hr
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.empty hc, Nat.zero_le _⟩
    · cases h
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem seqFrom_sound {k d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {acc ys : List Value} {r : Rest s₀} (h : seqFrom k d s₀ s hs acc = some (ys, r)) :
    ∃ xs, ys = acc.reverse ++ xs ∧ SeqFrom k s xs r.1 ∧ ∀ x ∈ xs, x.depth ≤ d := by
  unfold seqFrom at h
  split at h
  · rename_i t _
    have hlt : t.length < ('-' :: t).length := by simp
    dsimp only at h
    split at h
    · rename_i x r' hr hE
      obtain ⟨hS, hdx⟩ := seqEntry_sound hE
      split at h
      · rename_i hc
        have hlt' : (r'.drop k).length < ('-' :: t).length := by
          rw [List.length_drop]
          simp only [List.length_cons]
          omega
        obtain ⟨xs, hys, hF, hdxs⟩ := seqFrom_sound h
        exact ⟨x :: xs, by simp [hys], .cons hS hc.1 hc.2 hF, cons_depth hdx hdxs⟩
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[x], by simp, .last hS hc, cons_depth hdx (by simp)⟩
    · cases h
  · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem seqEntry_sound {k d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} {r : Rest s₀} (h : seqEntry k d s₀ s hs = some (v, r)) :
    SeqEntry k s v r.1 ∧ v.depth ≤ d := by
  unfold seqEntry at h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i hc
      have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length hc.1
      obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨xs, hys, hS, hdx⟩ := seqFrom_sound he
      simp only [List.reverse_nil, List.nil_append] at hys
      subst hys
      exact ⟨.sequence hc.1 hc.2.1 hS, by have := depth_array_le hdx; omega⟩
    · cases h
  rcases orElse_eq_some h with h | ⟨-, h⟩
  · split at h
    · rename_i hc
      have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length hc.1
      obtain ⟨⟨ys, r'⟩, he, hv⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v', ht, hv'⟩ := Option.map_eq_some_iff.mp hv
      simp only [Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain ⟨ms, hys, hM, hdm⟩ := mapFrom_sound he
      simp only [List.reverse_nil, List.nil_append] at hys
      subst hys
      obtain ⟨sorted, rfl, hperm, hkeys⟩ := table?_some ht
      exact ⟨.mapping hc.1 hM hperm hkeys, by have := depth_table_le hperm hdm; omega⟩
    · cases h
  · obtain ⟨hB, hd⟩ := blockAfter_sound h
    exact ⟨.node hB, hd⟩
termination_by (s.length, 3)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem mapFrom_sound {k d : Nat} {s₀ s : List Char} {hs : s.length ≤ s₀.length}
    {acc ys : List (String × Value)} {r : Rest s₀} (h : mapFrom k d s₀ s hs acc = some (ys, r)) :
    ∃ ms, ys = acc.reverse ++ ms ∧ MapFrom k s ms r.1 ∧ ∀ m ∈ ms, m.2.depth ≤ d := by
  unfold mapFrom at h
  split at h
  · rename_i key u hk
    have hlt : u.length < s.length := mapKey?_length hk
    obtain ⟨t, hb, hc, hlen⟩ := mapKey?_some.mp hk
    dsimp only at h
    split at h
    · rename_i v r' hr hB
      obtain ⟨hA, hd⟩ := blockAfter_sound hB
      have hE : MapEntry k s (key, v) r' := .mk hb hc hlen hA
      split at h
      · rename_i u' hl
        have hlt' : u'.length < s.length := by have := lineAt_length hl; omega
        obtain ⟨ms, hys, hM, hdm⟩ := mapFrom_sound h
        exact ⟨(key, v) :: ms, by simp [hys], .cons hE hl hM, cons_depth₂ hd hdm⟩
      · rename_i hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[(key, v)], by simp, .last hE hl, cons_depth₂ hd (by simp)⟩
    · cases h
  · cases h
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

end

/-! ### Completeness: what holds, the reader reads -/

theorem flowNode_eq {n : Int} {inFlow : Bool} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} (h : FlowNode n inFlow s v r) (hsome : (flowNode n inFlow d s₀ s hs).isSome) :
    ∃ hr, flowNode n inFlow d s₀ s hs = some (v, ⟨r, hr⟩) := by
  obtain ⟨⟨v', ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, rfl⟩ := FlowNode.unique (flowNode_sound he).1 h
  exact ⟨hr', he⟩

theorem flowEntries_eq {n : Int} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {acc xs : List Value} (h : FlowEntries n s xs r) (hsome : (flowEntries n d s₀ s hs acc).isSome) :
    ∃ hr, flowEntries n d s₀ s hs acc = some (acc.reverse ++ xs, ⟨r, hr⟩) := by
  obtain ⟨⟨ys, ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨xs', rfl, h', -⟩ := flowEntries_sound he
  obtain ⟨rfl, rfl⟩ := FlowEntries.unique h' h
  exact ⟨hr', he⟩

theorem flowPairs_eq {n : Int} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {acc ms : List (String × Value)} (h : FlowPairs n s ms r) (hsome : (flowPairs n d s₀ s hs acc).isSome) :
    ∃ hr, flowPairs n d s₀ s hs acc = some (acc.reverse ++ ms, ⟨r, hr⟩) := by
  obtain ⟨⟨ys, ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ms', rfl, h', -⟩ := flowPairs_sound he
  obtain ⟨rfl, rfl⟩ := FlowPairs.unique h' h
  exact ⟨hr', he⟩

theorem flowPair_eq {n : Int} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {m : String × Value} (h : FlowPair n s m r) (hsome : (flowPair n d s₀ s hs).isSome) :
    ∃ hr, flowPair n d s₀ s hs = some (m, ⟨r, hr⟩) := by
  obtain ⟨⟨m', ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, rfl⟩ := FlowPair.unique (flowPair_sound he).1 h
  exact ⟨hr', he⟩

theorem blockAfter_eq {n : Int} {out : Bool} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} (h : BlockAfter n out s v r) (hsome : (blockAfter n out d s₀ s hs).isSome) :
    ∃ hr, blockAfter n out d s₀ s hs = some (v, ⟨r, hr⟩) := by
  obtain ⟨⟨v', ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, rfl⟩ := BlockAfter.unique (blockAfter_sound he).1 h
  exact ⟨hr', he⟩

theorem blockLines_eq {n : Int} {out : Bool} {d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} (h : BlockLines n out s v r) (hsome : (blockLines n out d s₀ s hs).isSome) :
    ∃ hr, blockLines n out d s₀ s hs = some (v, ⟨r, hr⟩) := by
  obtain ⟨⟨v', ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, rfl⟩ := BlockLines.unique (blockLines_sound he).1 h
  exact ⟨hr', he⟩

theorem seqEntry_eq {k d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {v : Value} (h : SeqEntry k s v r) (hsome : (seqEntry k d s₀ s hs).isSome) :
    ∃ hr, seqEntry k d s₀ s hs = some (v, ⟨r, hr⟩) := by
  obtain ⟨⟨v', ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, rfl⟩ := SeqEntry.unique (seqEntry_sound he).1 h
  exact ⟨hr', he⟩

theorem mapFrom_eq {k d : Nat} {s₀ s r : List Char} {hs : s.length ≤ s₀.length}
    {acc ms : List (String × Value)} (h : MapFrom k s ms r) (hsome : (mapFrom k d s₀ s hs acc).isSome) :
    ∃ hr, mapFrom k d s₀ s hs acc = some (acc.reverse ++ ms, ⟨r, hr⟩) := by
  obtain ⟨⟨ys, ⟨r', hr'⟩⟩, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ms', rfl, h', -⟩ := mapFrom_sound he
  obtain ⟨rfl, rfl⟩ := MapFrom.unique h' h
  exact ⟨hr', he⟩

theorem plain?_bracket (inFlow : Bool) (t : List Char) : plain? inFlow ('[' :: t) = none := by
  simp [plain?, plainFirst, indicator]

theorem plain?_brace (inFlow : Bool) (t : List Char) : plain? inFlow ('{' :: t) = none := by
  simp [plain?, plainFirst, indicator]

theorem mem_tail_depth {d : Nat} {x : Value} {xs : List Value} (h : ∀ y ∈ x :: xs, y.depth ≤ d) :
    ∀ y ∈ xs, y.depth ≤ d := fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem mem_tail_depth₂ {d : Nat} {m : String × Value} {ms : List (String × Value)}
    (h : ∀ y ∈ m :: ms, y.2.depth ≤ d) : ∀ y ∈ ms, y.2.depth ≤ d := fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem cons_ne {c c' : Char} {r r' : List Char} (h : c ≠ c') : c :: r ≠ c' :: r' := fun e => h (List.cons.inj e).1

mutual

theorem flowNode_complete {n : Int} {inFlow : Bool} {s r : List Char} {v : Value} (h : FlowNode n inFlow s v r)
    {d : Nat} (hd : v.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) :
    (flowNode n inFlow d s₀ s hs).isSome := by
  cases h with
  | plain hp hres =>
    unfold flowNode
    split
    · rw [plain?_bracket] at hp
      cases hp
    · rw [plain?_brace] at hp
      cases hp
    · apply isSome_orElse_right
      split
      · rename_i t' r' hp'
        rw [plainF?_eq, hp] at hp'
        cases hp'
        simp [resolveF_eq, hres]
      · rename_i hp'
        rw [plainF?_eq, hp] at hp'
        cases hp'
  | quoted hq =>
    unfold flowNode
    split
    · cases hq
    · cases hq
    · apply isSome_orElse_left
      split
      · rfl
      · rename_i hq'
        rw [quotedF?_eq, hq] at hq'
        cases hq'
  | emptySequence hsep =>
    rename_i t
    rw [flowNode.eq_1, ite_eq_right (by simp [Value.depth] at hd; omega)]
    split
    · rfl
    · rename_i hne
      exact absurd (by rw [sepF_eq]; exact hsep) (hne _)
  | sequence hE =>
    rename_i t xs
    obtain ⟨hd0, hxs⟩ := depth_array_items hd
    rw [flowNode.eq_1, ite_eq_right hd0]
    split
    · rfl
    · have hlt : (sepF n t).length < ('[' :: t).length := by
        have := sepF_length n t
        simp only [List.length_cons]
        omega
      dsimp only
      rw [Option.isSome_map]
      exact flowEntries_complete (by rw [sepF_eq]; exact hE) hxs s₀ _ []
  | emptyMapping hsep =>
    rename_i t
    rw [flowNode.eq_2, ite_eq_right (by simp [Value.depth] at hd; omega)]
    split
    · rfl
    · rename_i hne
      exact absurd (by rw [sepF_eq]; exact hsep) (hne _)
  | mapping hP hperm hkeys =>
    rename_i t ms sorted
    obtain ⟨hd0, hms⟩ := depth_table_members hperm hd
    rw [flowNode.eq_2, ite_eq_right hd0]
    split
    · rfl
    · have hlt : (sepF n t).length < ('{' :: t).length := by
        have := sepF_length n t
        simp only [List.length_cons]
        omega
      dsimp only
      have hP' : FlowPairs n (sepF n t) ms r := by rw [sepF_eq]; exact hP
      obtain ⟨hr, he⟩ := flowPairs_eq hP' (flowPairs_complete hP' hms s₀ _ [])
      rw [he]
      simp [table?_of hperm hkeys]
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowEntries_complete {n : Int} {s r : List Char} {xs : List Value} (h : FlowEntries n s xs r)
    {d : Nat} (hd : ∀ x ∈ xs, x.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    (flowEntries n d s₀ s hs acc).isSome := by
  rw [flowEntries.eq_1]
  cases h with
  | last hN hsep =>
    rename_i t x
    obtain ⟨ht, he⟩ := flowNode_eq hN (flowNode_complete hN (hd x List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep
    split
    · rfl
    · rename_i u hu
      rw [hsep] at hu
      exact absurd hu (cons_ne (by decide))
    · rename_i hne _
      exact absurd hsep (hne _)
  | trailing hN hsep hsep' =>
    rename_i t u x
    obtain ⟨ht, he⟩ := flowNode_eq hN (flowNode_complete hN (hd x List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep hsep'
    split
    · rename_i r' hr'
      rw [hsep] at hr'
      exact absurd hr' (cons_ne (by decide))
    · rename_i u' hu'
      rw [hsep] at hu'
      cases hu'
      split
      · rfl
      · rename_i hne
        exact absurd hsep' (hne _)
    · rename_i _ hne
      exact absurd hsep (hne _)
  | cons hN hsep hE =>
    rename_i t u x xs
    obtain ⟨ht, he⟩ := flowNode_eq hN (flowNode_complete hN (hd x List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep
    split
    · rename_i r' hr'
      rw [hsep] at hr'
      exact absurd hr' (cons_ne (by decide))
    · rename_i u' hu'
      rw [hsep] at hu'
      cases hu'
      split
      · rfl
      · have hlt : (sepF n u).length < s.length := by
          have := sepF_lt hsep
          have := sepF_length n u
          omega
        exact flowEntries_complete (by rw [sepF_eq]; exact hE) (mem_tail_depth hd) s₀ _ _
    · rename_i _ hne
      exact absurd hsep (hne _)
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowPairs_complete {n : Int} {s r : List Char} {ms : List (String × Value)} (h : FlowPairs n s ms r)
    {d : Nat} (hd : ∀ m ∈ ms, m.2.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length)
    (acc : List (String × Value)) : (flowPairs n d s₀ s hs acc).isSome := by
  rw [flowPairs.eq_1]
  cases h with
  | last hN hsep =>
    rename_i t m
    obtain ⟨ht, he⟩ := flowPair_eq hN (flowPair_complete hN (hd m List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep
    split
    · rfl
    · rename_i u hu
      rw [hsep] at hu
      exact absurd hu (cons_ne (by decide))
    · rename_i hne _
      exact absurd hsep (hne _)
  | trailing hN hsep hsep' =>
    rename_i t u m
    obtain ⟨ht, he⟩ := flowPair_eq hN (flowPair_complete hN (hd m List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep hsep'
    split
    · rename_i r' hr'
      rw [hsep] at hr'
      exact absurd hr' (cons_ne (by decide))
    · rename_i u' hu'
      rw [hsep] at hu'
      cases hu'
      split
      · rfl
      · rename_i hne
        exact absurd hsep' (hne _)
    · rename_i _ hne
      exact absurd hsep (hne _)
  | cons hN hsep hP =>
    rename_i t u m ms
    obtain ⟨ht, he⟩ := flowPair_eq hN (flowPair_complete hN (hd m List.mem_cons_self) s (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [← sepF_eq] at hsep
    split
    · rename_i r' hr'
      rw [hsep] at hr'
      exact absurd hr' (cons_ne (by decide))
    · rename_i u' hu'
      rw [hsep] at hu'
      cases hu'
      split
      · rfl
      · have hlt : (sepF n u).length < s.length := by
          have := sepF_lt hsep
          have := sepF_length n u
          omega
        exact flowPairs_complete (by rw [sepF_eq]; exact hP) (mem_tail_depth₂ hd) s₀ _ _
    · rename_i _ hne
      exact absurd hsep (hne _)
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem flowPair_complete {n : Int} {s r : List Char} {m : String × Value} (h : FlowPair n s m r)
    {d : Nat} (hd : m.2.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) :
    (flowPair n d s₀ s hs).isSome := by
  unfold flowPair
  cases h with
  | plain hp hres hsep hsafe hx hN =>
    rename_i t u w x k v
    apply isSome_orElse_right
    dsimp only
    split
    · rename_i t' u' hp'
      rw [plainF?_eq, hp] at hp'
      cases hp'
      rw [resolveF_eq, hres]
      dsimp only
      rw [← sepF_eq] at hsep
      split
      · rename_i w' hw'
        rw [hsep] at hw'
        cases hw'
        rw [hsafe]
        simp only [Bool.false_eq_true, ite_false]
        split
        · rename_i x' hx'
          rw [separateF?_eq, hx] at hx'
          cases hx'
          have hlt : x.length < s.length := by
            have := plainF?_length (by rw [plainF?_eq]; exact hp)
            have := sepF_lt hsep
            have := separateF?_length (by rw [separateF?_eq]; exact hx)
            omega
          rw [Option.isSome_map]
          exact flowNode_complete hN hd s₀ _
        · rename_i hx'
          rw [separateF?_eq, hx] at hx'
          cases hx'
      · rename_i hne
        exact absurd hsep (hne _)
    · rename_i hp'
      rw [plainF?_eq, hp] at hp'
      cases hp'
  | quoted hq hsep hN =>
    rename_i t u w v
    apply isSome_orElse_left
    split
    · rename_i t' u' hq'
      rw [quotedF?_eq, hq] at hq'
      cases hq'
      rw [← sepF_eq] at hsep
      split
      · rename_i w' hw'
        rw [hsep] at hw'
        cases hw'
        have hlt : (sepF n w).length < s.length := by
          have := quoted?_length hq
          have := sepF_lt hsep
          have := sepF_length n w
          omega
        dsimp only
        rw [Option.isSome_map]
        exact flowNode_complete (by rw [sepF_eq]; exact hN) hd s₀ _
      · rename_i hne
        exact absurd hsep (hne _)
    · rename_i hq'
      rw [quotedF?_eq, hq] at hq'
      cases hq'
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem blockAfter_complete {n : Int} {out : Bool} {s r : List Char} {v : Value} (h : BlockAfter n out s v r)
    {d : Nat} (hd : v.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) :
    (blockAfter n out d s₀ s hs).isSome := by
  rw [blockAfter.eq_1]
  cases h with
  | literal hw hdrop hl =>
    rename_i t text
    apply isSome_orElse_left
    rw [dite_eq_left hw]
    apply isSome_orElse_left
    split
    · rename_i t' hd'
      rw [hdrop] at hd'
      cases hd'
      split
      · rfl
      · rename_i hl'
        rw [literalF?_eq, hl] at hl'
        cases hl'
    · rename_i hne
      exact absurd hdrop (hne _)
  | flow hw hN hr =>
    rename_i t u
    apply isSome_orElse_left
    rw [dite_eq_left hw]
    apply isSome_orElse_right
    have hlt : (s.dropWhile white).length < s.length := dropWhile_white_length hw
    dsimp only
    obtain ⟨hu, he⟩ := flowNode_eq hN (flowNode_complete hN hd s₀ _)
    rw [he]
    dsimp only
    split
    · rfl
    · rename_i hr'
      rw [hr] at hr'
      cases hr'
  | lines hr hL =>
    rename_i t
    apply isSome_orElse_right
    dsimp only
    split
    · rename_i t' hr'
      rw [hr] at hr'
      cases hr'
      have hlt : (skipLines t).length ≤ s.length := by
        have := skipLines_length t
        have := restOfLine?_length_le hr
        omega
      exact blockLines_complete (by rw [skipLines_eq]; exact hL) hd s₀ _
    · rename_i hr'
      rw [hr] at hr'
      cases hr'
termination_by (s.length, 2)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem blockLines_complete {n : Int} {out : Bool} {s r : List Char} {v : Value} (h : BlockLines n out s v r)
    {d : Nat} (hd : v.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) :
    (blockLines n out d s₀ s hs).isSome := by
  unfold blockLines
  cases h with
  | literal hp hl =>
    rename_i t text
    apply isSome_orElse_left
    split
    · rename_i t' hp'
      rw [hp] at hp'
      cases hp'
      split
      · rfl
      · rename_i hl'
        rw [literalF?_eq, hl] at hl'
        cases hl'
    · rename_i hne
      exact absurd hp (hne _)
  | sequence hss hind hS =>
    rename_i xs
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_left
    obtain ⟨hd0, hxs⟩ := depth_array_items hd
    rw [ite_eq_left ⟨hss, hind, hd0⟩]
    have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
    rw [Option.isSome_map]
    exact seqFrom_complete hS hxs s₀ _ []
  | mapping hind hM hperm hkeys =>
    rename_i ms sorted
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_right
    apply isSome_orElse_left
    obtain ⟨hd0, hms⟩ := depth_table_members hperm hd
    rw [ite_eq_left ⟨hind, hd0⟩]
    have hlt : (s.drop (indentOf s)).length ≤ s.length := drop_indentOf_le s
    obtain ⟨hr, he⟩ := mapFrom_eq hM (mapFrom_complete hM hms s₀ _ [])
    rw [he]
    simp [table?_of hperm hkeys]
  | flow hp hN hr =>
    rename_i t u w
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_right
    apply isSome_orElse_right
    apply isSome_orElse_left
    split
    · rename_i t' hp'
      rw [hp] at hp'
      cases hp'
      have hlt : t.length ≤ s.length := linePrefix?_length hp
      obtain ⟨hu, he⟩ := flowNode_eq hN (flowNode_complete hN hd s₀ _)
      rw [he]
      dsimp only
      split
      · rfl
      · rename_i hr'
        rw [hr] at hr'
        cases hr'
    · rename_i hp'
      rw [hp] at hp'
      cases hp'
  | empty hc =>
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_right
    apply isSome_orElse_right
    apply isSome_orElse_right
    rw [ite_eq_left hc]
    rfl
termination_by (s.length, 1)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem seqFrom_complete {k : Nat} {s r : List Char} {xs : List Value} (h : SeqFrom k s xs r)
    {d : Nat} (hd : ∀ x ∈ xs, x.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) (acc : List Value) :
    (seqFrom k d s₀ s hs acc).isSome := by
  cases h with
  | last hE hc =>
    rename_i t x
    rw [seqFrom.eq_1]
    have hlt : t.length < ('-' :: t).length := by simp
    obtain ⟨hr, he⟩ := seqEntry_eq hE (seqEntry_complete hE (hd x List.mem_cons_self) t (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [ite_eq_right hc]
    rfl
  | cons hE hk hss hF =>
    rename_i t r' x xs
    rw [seqFrom.eq_1]
    have hlt : t.length < ('-' :: t).length := by simp
    obtain ⟨hr, he⟩ := seqEntry_eq hE (seqEntry_complete hE (hd x List.mem_cons_self) t (Nat.le_refl _))
    rw [he]
    dsimp only
    rw [ite_eq_left ⟨hk, hss⟩]
    have hlt' : (r'.drop k).length < ('-' :: t).length := by
      rw [List.length_drop]
      simp only [List.length_cons]
      omega
    exact seqFrom_complete hF (mem_tail_depth hd) s₀ _ _
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem seqEntry_complete {k : Nat} {s r : List Char} {v : Value} (h : SeqEntry k s v r)
    {d : Nat} (hd : v.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length) :
    (seqEntry k d s₀ s hs).isSome := by
  unfold seqEntry
  cases h with
  | sequence hm hss hS =>
    rename_i xs
    apply isSome_orElse_left
    obtain ⟨hd0, hxs⟩ := depth_array_items hd
    rw [dite_eq_left ⟨hm, hss, hd0⟩]
    have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length hm
    dsimp only
    rw [Option.isSome_map]
    exact seqFrom_complete hS hxs s₀ _ []
  | mapping hm hM hperm hkeys =>
    rename_i ms sorted
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_left
    obtain ⟨hd0, hms⟩ := depth_table_members hperm hd
    rw [dite_eq_left ⟨hm, hd0⟩]
    have hlt : (s.drop (indentOf s)).length < s.length := drop_indentOf_length hm
    obtain ⟨hr, he⟩ := mapFrom_eq hM (mapFrom_complete hM hms s₀ _ [])
    rw [he]
    simp [table?_of hperm hkeys]
  | node hB =>
    apply isSome_orElse_right
    dsimp only
    apply isSome_orElse_right
    exact blockAfter_complete hB hd s₀ hs
termination_by (s.length, 3)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

theorem mapFrom_complete {k : Nat} {s r : List Char} {ms : List (String × Value)} (h : MapFrom k s ms r)
    {d : Nat} (hd : ∀ m ∈ ms, m.2.depth ≤ d) (s₀ : List Char) (hs : s.length ≤ s₀.length)
    (acc : List (String × Value)) : (mapFrom k d s₀ s hs acc).isSome := by
  unfold mapFrom
  cases h with
  | last hE hl =>
    cases hE with
    | mk hb hc hlen hA =>
      rename_i t u key v
      have hk : mapKey? s = some (key, u) := mapKey?_some.mpr ⟨t, hb, hc, hlen⟩
      have hlt : u.length < s.length := mapKey?_length hk
      split
      · rename_i key' u' hk'
        rw [hk] at hk'
        cases hk'
        dsimp only
        obtain ⟨hr, he⟩ := blockAfter_eq hA (blockAfter_complete hA (hd _ List.mem_cons_self) u (Nat.le_refl _))
        rw [he]
        dsimp only
        split
        · rename_i u'' hl'
          rw [hl] at hl'
          cases hl'
        · rfl
      · rename_i hk'
        rw [hk] at hk'
        cases hk'
  | cons hE hl hM =>
    rename_i r₁ u₁ m ms
    cases hE with
    | mk hb hc hlen hA =>
      rename_i t u key v
      have hk : mapKey? s = some (key, u) := mapKey?_some.mpr ⟨t, hb, hc, hlen⟩
      have hlt : u.length < s.length := mapKey?_length hk
      split
      · rename_i key' u' hk'
        rw [hk] at hk'
        cases hk'
        dsimp only
        obtain ⟨hr, he⟩ := blockAfter_eq hA (blockAfter_complete hA (hd _ List.mem_cons_self) u (Nat.le_refl _))
        rw [he]
        dsimp only
        split
        · rename_i u'' hl'
          rw [hl] at hl'
          cases hl'
          have hlt' : u₁.length < s.length := by have := lineAt_length hl; omega
          exact mapFrom_complete hM (mem_tail_depth₂ hd) s₀ _ _
        · rename_i hl'
          rw [hl] at hl'
          cases hl'
      · rename_i hk'
        rw [hk] at hk'
        cases hk'
termination_by (s.length, 0)
decreasing_by
  all_goals
    subst_vars
    first
    | exact lex_left (by assumption)
    | exact lex_right (by assumption) (by decide)
    | exact lex_right (Nat.le_refl _) (by decide)

end

/-! ### Documents and texts -/

theorem finish_some {s₀ : List Char} {o : Option (Value × Rest s₀)} {v : Value} (h : finish o = some v) :
    ∃ r : Rest s₀, o = some (v, r) ∧ commentLines r.1 = [] := by
  unfold finish at h
  obtain ⟨⟨v', r⟩, ho, hv⟩ := Option.bind_eq_some_iff.mp h
  split at hv
  · rename_i hr
    cases hv
    exact ⟨r, ho, by rw [← skipLines_eq]; exact hr⟩
  · cases hv

theorem finish_of {s₀ r : List Char} {hr : r.length ≤ s₀.length} {o : Option (Value × Rest s₀)} {v : Value}
    (ho : o = some (v, ⟨r, hr⟩)) (h : commentLines r = []) : finish o = some v := by
  rw [ho]
  simp only [finish, Option.bind_some, skipLines_eq, h, ite_true]

theorem document_sound {d : Nat} {s : List Char} {v : Value} (h : document d s = some v) :
    Document s v ∧ v.depth ≤ d := by
  unfold document at h
  split at h
  · rename_i hm
    split at h
    · obtain ⟨r, ho, hr⟩ := finish_some h
      obtain ⟨hB, hd⟩ := blockAfter_sound ho
      exact ⟨.explicit hm hB hr, hd⟩
    · cases h
  · rename_i hm
    split at h
    · cases h
    · rename_i hne
      obtain ⟨r, ho, hr⟩ := finish_some h
      obtain ⟨hL, hd⟩ := blockLines_sound ho
      exact ⟨.bare hne (by simpa using hm) hL hr, hd⟩

theorem document_complete {s : List Char} {v : Value} (h : Document s v) {d : Nat} (hd : v.depth ≤ d) :
    document d s = some v := by
  cases h with
  | explicit hm hB hr =>
    rename_i t r
    unfold document
    rw [ite_eq_left hm]
    obtain ⟨hr', he⟩ := blockAfter_eq hB (blockAfter_complete hB hd t (Nat.le_refl _))
    exact finish_of he hr
  | bare hne hm hL hr =>
    rename_i r
    unfold document
    rw [ite_eq_right (by simp [hm]), ite_eq_right hne]
    obtain ⟨hr', he⟩ := blockLines_eq hL (blockLines_complete hL hd s (Nat.le_refl _))
    exact finish_of he hr

theorem ends_sound {s : List Char} (h : ends s = true) : Ends s := by
  unfold ends at h
  split at h
  · exact .done
  · rename_i t
    split at h
    · rename_i r hr
      have : (skipLines r).length < ('.' :: '.' :: '.' :: t).length := by
        have := skipLines_length r
        have := restOfLine?_length_le hr
        simp only [List.length_cons]
        omega
      exact .suffix hr (by rw [← skipLines_eq]; exact ends_sound h)
    · cases h
  · cases h
termination_by s.length

theorem ends_complete {s : List Char} (h : Ends s) : ends s = true := by
  induction h with
  | done => simp [ends]
  | suffix hr _ ih =>
    rename_i t r
    rw [ends]
    split
    · rename_i r' hr'
      rw [hr] at hr'
      cases hr'
      simp only [skipLines_eq]
      exact ih
    · rename_i hr'
      rw [hr] at hr'
      cases hr'

theorem text_iff {cs : List Char} {v : Value} :
    Text cs v ↔ Document (splitDocument (skipLines (dropBom cs))).1 v ∧
      Ends (splitDocument (skipLines (dropBom cs))).2 := by
  unfold Text
  rw [skipLines_eq]
  split
  · rfl
  · rename_i hne
    have : dropBom cs = cs := by
      rw [dropBom.eq_2]
      intro t' h'
      exact hne t' h'
    rw [this]

theorem text_sound {d : Nat} {cs : List Char} {v : Value} (h : text d cs = some v) : Text cs v ∧ v.depth ≤ d := by
  unfold text at h
  rw [splitLoop_eq] at h
  simp only [List.reverse_nil, List.nil_append] at h
  split at h
  · rename_i he
    obtain ⟨hD, hd⟩ := document_sound h
    exact ⟨text_iff.mpr ⟨hD, ends_sound he⟩, hd⟩
  · cases h

theorem text_complete {cs : List Char} {v : Value} (h : Text cs v) {d : Nat} (hd : v.depth ≤ d) :
    text d cs = some v := by
  obtain ⟨hD, hE⟩ := text_iff.mp h
  unfold text
  rw [splitLoop_eq]
  simp only [List.reverse_nil, List.nil_append]
  rw [ite_eq_left (ends_complete hE)]
  exact document_complete hD hd

/-! ### The reader -/

/-- Bytes read as a value exactly when they are the UTF-8 encoding of a YAML text that holds it, no deeper than
the bound. -/
theorem read_text (maxDepth : Nat) (b : ByteArray) (v : Value) :
    read maxDepth b = .ok v ↔ Holds b v ∧ v.depth ≤ maxDepth := by
  unfold read
  constructor
  · intro h
    split at h
    · rename_i s hs
      split at h
      · rename_i v' hv
        cases h
        obtain ⟨ht, hd⟩ := text_sound hv
        exact ⟨⟨s, hs, ht⟩, hd⟩
      · cases h
    · cases h
  · rintro ⟨⟨s, hs, ht⟩, hd⟩
    rw [hs]
    simp only [text_complete ht hd]

/-! ### Kills of read_text -/

theorem not_holds_empty (v : Value) : ¬ Holds ByteArray.empty v := by
  rintro ⟨s, hs, ht⟩
  have he : String.fromUTF8? ByteArray.empty = some "" := by decide
  rw [he] at hs
  cases hs
  obtain ⟨hD, -⟩ := text_iff.mp ht
  have h1 : skipLines (dropBom "".toList) = [] := by
    show skipLines [] = []
    rw [skipLines]
  rw [h1, splitDocument_none (l := []) rfl] at hD
  cases hD with
  | bare hne => exact hne rfl

theorem holds_a : Holds ⟨#[97]⟩ (.string "a") := by
  refine ⟨"a", by decide, text_iff.mpr ?_⟩
  have h1 : skipLines (dropBom "a".toList) = ['a'] := by
    show skipLines ['a'] = ['a']
    rw [skipLines]
    rfl
  rw [h1, splitDocument_none (l := ['a']) rfl]
  have hp : plain? false ['a'] = some (['a'], []) := by
    simp only [plain?, plainRest_nil (inFlow := false) (s := []) rfl]
    rfl
  have hr : resolve ['a'] = some (.string "a") := by rfl
  refine ⟨.bare (by simp) rfl (.flow (t := ['a']) (u := []) (w := []) (by decide) (.plain hp hr) rfl) ?_, .done⟩
  rw [← skipLines_eq, ← skipLines_eq, skipLines, skipLines]

theorem not_json_a (v : Value) : ¬ ExactJSON.Holds ⟨#[97]⟩ v := by
  rintro ⟨s, hs, ht⟩
  have he : String.fromUTF8? ⟨#[97]⟩ = some "a" := by decide
  rw [he] at hs
  cases hs
  obtain ⟨a, b, c, hcs, ha, hb, hc⟩ := Rfc8259.text_iff_strict.mp ht
  have hcs' : ['a'] = a ++ b ++ c := hcs
  have hnw : ¬ ('a' = ' ' ∨ 'a' = '\t' ∨ 'a' = '\n' ∨ 'a' = '\r') := by decide
  match a, b, c, hcs' with
  | [], ['a'], [], _ =>
    cases hb with
    | number hn =>
      obtain ⟨negative, whole, f, e, fraction, exponent, hcs, hw, -, -, -⟩ := hn
      cases negative with
      | true => simp at hcs
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.nil_append] at hcs
        obtain ⟨⟨hne, hdig⟩, -⟩ := hw
        match whole, hcs, hne, hdig with
        | [w], hcs, _, hdig =>
          have : w = 'a' := by simp at hcs; exact hcs.1.symm
          subst this
          exact absurd (hdig 'a' (by simp)) (by decide)
        | w :: w' :: ws, hcs, _, _ => simp at hcs
    | string hs =>
      obtain ⟨t, held, hcs, -⟩ := hs
      simp at hcs
  | [], [], ['a'], _ => exact hnw (hc 'a' (by simp))
  | ['a'], [], [], _ => exact hnw (ha 'a' (by simp))
  | x :: y :: z, _, _, h => simp at h
  | [], x :: y :: z, _, h => simp at h
  | [], [], x :: y :: z, h => simp at h
  | [x], x' :: z, _, h => simp at h
  | [x], [], x' :: z, h => simp at h
  | [], [x], x' :: z, h => simp at h

/-- read_text rejects a reader that reads everything as null. -/
theorem read_text_rejects_null : kill% read_text (read := fun _ _ => .ok .null) := by
  intro h
  exact not_holds_empty .null ((h 0 ByteArray.empty .null).mp rfl).1

/-- read_text rejects ExactJSON's reader of JSON, which refuses YAML that is not JSON. -/
theorem read_text_rejects_json : kill% read_text (read := Value.read) := by
  intro h
  have hj := (h 0 ⟨#[97]⟩ (.string "a")).mpr ⟨holds_a, Nat.le_refl _⟩
  exact not_json_a _ ((ExactJSON.read_text 0 _ _).mp hj).1

end ExactJSON.YAML

end
