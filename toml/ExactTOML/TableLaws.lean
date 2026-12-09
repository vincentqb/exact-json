module

public import ExactTOML.Table

/-!
Each operation on the reader's tables agrees with the operation of `build` that it stands for (`tput_agrees`,
`twithin_agrees`, `tunderHeader_agrees`, `tdefine_agrees`, `tappend_agrees`, `tpathDepth_eq`): on members whose index is
right, it fails exactly where that fails, and otherwise gives members, again rightly indexed, that stand for what that
gives. And the values that the reader takes from a tree are those of the node it stands for (`toValue_abs`,
`sortedF_eq`, `depthF_eq`).
-/

public section

namespace ExactJSON.TOML

/-! ### What trees stand for -/

/-- The members that the members `ms` stand for. -/
abbrev absM (ms : Array (String × Tree)) : List (String × Node) := absMembers ms.toList

theorem absMembers_eq (l : List (String × Tree)) : absMembers l = l.map fun p => (p.1, p.2.abs) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, t⟩ := p
    simp [absMembers, ih]

theorem absElements_eq (es : List Members) : absElements es = es.map fun e => absM e.1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨ms⟩, ix⟩ := e
    simp [absElements, ih, absM]

theorem abs_table (kind : Kind) (ms : Array (String × Tree)) (ix : Index) :
    (Tree.table kind ms ix).abs = .table kind (absM ms) := by
  cases ms
  rfl

theorem abs_tables (es : List Members) : (Tree.tables es).abs = .tables (es.map fun e => absM e.1) := by
  simp [Tree.abs, absElements_eq]

theorem abs_value (v : Value) : (Tree.value v).abs = .value v := rfl

theorem absM_eq (ms : Array (String × Tree)) : absM ms = ms.toList.map fun p => (p.1, p.2.abs) :=
  absMembers_eq _

theorem absM_empty : absM #[] = [] := rfl

theorem absM_push (ms : Array (String × Tree)) (k : String) (t : Tree) :
    absM (ms.push (k, t)) = absM ms ++ [(k, t.abs)] := by
  simp [absM_eq]

/-! ### Indexes -/

/-- The index `ix` gives the position of each key of the members `ms`, which are distinct. -/
structure Indexed (ms : Array (String × Tree)) (ix : Index) : Prop where
  nodup : (ms.toList.map (·.1)).Nodup
  index : ∀ (k : String) (i : Nat), ix[k]? = some i ↔ ∃ h : i < ms.size, ms[i].1 = k

/-- Every table in the tree is rightly indexed. -/
inductive Tree.Good : Tree → Prop
  | value (v : Value) : Tree.Good (.value v)
  | table {kind : Kind} {ms : Array (String × Tree)} {ix : Index} :
      Indexed ms ix → (∀ p ∈ ms.toList, Tree.Good p.2) → Tree.Good (.table kind ms ix)
  | tables {es : List Members} :
      (∀ e ∈ es, Indexed e.1 e.2) → (∀ e ∈ es, ∀ p ∈ e.1.toList, Tree.Good p.2) → Tree.Good (.tables es)

/-- The members `ms` are rightly indexed by `ix`, and so is every table in them. -/
@[expose] def TableGood (ms : Array (String × Tree)) (ix : Index) : Prop :=
  Indexed ms ix ∧ ∀ p ∈ ms.toList, Tree.Good p.2

theorem index_insert (ix : Index) (k a : String) (i : Nat) :
    (ix.insert k i)[a]? = if k = a then some i else ix[a]? := by
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases h : k = a
  · subst h
    simp
  · have : compare k a ≠ .eq := fun e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
    simp [h, this]

theorem Indexed.empty : Indexed #[] ∅ :=
  ⟨by simp, fun k i => by simp⟩

theorem TableGood.empty : TableGood #[] ∅ := ⟨Indexed.empty, by simp⟩

theorem Indexed.absent {ms : Array (String × Tree)} {ix : Index} {k : String} (h : Indexed ms ix)
    (hk : ix[k]? = none) : ∀ p ∈ ms.toList, p.1 ≠ k := by
  intro p hp hpk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have := (h.index k i).mpr ⟨by simpa using hi, by simpa using hpk⟩
  rw [hk] at this
  cases this

theorem Indexed.present {ms : Array (String × Tree)} {ix : Index} {k : String} {i : Nat} (h : Indexed ms ix)
    (hk : ix[k]? = some i) : ∃ hi : i < ms.size, ms[i].1 = k :=
  (h.index k i).mp hk

theorem Indexed.push {ms : Array (String × Tree)} {ix : Index} {k : String} (h : Indexed ms ix) (hk : ix[k]? = none)
    (t : Tree) : Indexed (ms.push (k, t)) (ix.insert k ms.size) := by
  have habs := h.absent hk
  refine ⟨?_, fun a i => ?_⟩
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact habs p hp
  · rw [index_insert]
    by_cases hka : k = a
    · subst hka
      simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by simp, by simp⟩
      · rintro ⟨hi, he⟩
        rw [Array.size_push] at hi
        rcases Nat.lt_or_ge i ms.size with hi' | hi'
        · have : ms[i].1 = k := by rwa [Array.getElem_push_lt hi'] at he
          exact absurd this (habs ms[i] (Array.getElem_mem_toList hi'))
        · omega
    · simp only [hka, ite_false]
      rw [h.index a i]
      constructor
      · rintro ⟨hi, he⟩
        exact ⟨by rw [Array.size_push]; omega, by rw [Array.getElem_push_lt hi]; exact he⟩
      · rintro ⟨hi, he⟩
        rw [Array.size_push] at hi
        rcases Nat.lt_or_ge i ms.size with hlt | hge
        · exact ⟨hlt, by rwa [Array.getElem_push_lt hlt] at he⟩
        · have : i = ms.size := by omega
          subst this
          rw [Array.getElem_push_eq] at he
          exact absurd he hka

theorem Indexed.set {ms : Array (String × Tree)} {ix : Index} {k : String} {i : Nat} (h : Indexed ms ix)
    (hi : i < ms.size) (hk : ms[i].1 = k) (t : Tree) : Indexed (ms.set i (k, t)) ix := by
  have hkeys : (ms.set i (k, t)).toList.map (·.1) = ms.toList.map (·.1) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, Array.toList_set, List.getElem_set]
    split
    · rename_i hij
      subst hij
      simp [← hk]
    · rfl
  refine ⟨by rw [hkeys]; exact h.nodup, fun a j => ?_⟩
  rw [h.index a j]
  constructor
  · rintro ⟨hj, he⟩
    refine ⟨by simpa using hj, ?_⟩
    rw [Array.getElem_set]
    split
    · rename_i hij
      subst hij
      simp [← he, hk]
    · exact he
  · rintro ⟨hj, he⟩
    refine ⟨by simpa using hj, ?_⟩
    rw [Array.getElem_set] at he
    split at he
    · rename_i hij
      subst hij
      rw [← he, hk]
    · exact he

/-! ### Looking up and replacing -/

theorem lookup_eq_none {β : Type} {l : List (String × β)} {k : String} (h : ∀ p ∈ l, p.1 ≠ k) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    have hak : a ≠ k := h (a, b) List.mem_cons_self
    have : (k == a) = false := by simpa using fun e => hak e.symm
    simp only [List.lookup, this]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lookup_getElem {β : Type} {l : List (String × β)} {i : Nat} (hl : (l.map (·.1)).Nodup) (hi : i < l.length) :
    l.lookup l[i].1 = some l[i].2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    cases i with
    | zero => simp [List.lookup]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hl
      have hne : l[i].1 ≠ a := fun e => hl.1 l[i] (List.getElem_mem hi') e
      have : (l[i].1 == a) = false := by simpa using hne
      simp only [List.getElem_cons_succ, List.lookup, this]
      exact ih hl.2 hi'

theorem lookup_absM_none {ms : Array (String × Tree)} {ix : Index} {k : String} (h : Indexed ms ix)
    (hk : ix[k]? = none) : (absM ms).lookup k = none := by
  apply lookup_eq_none
  intro p hp
  rw [absM_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h.absent hk q hq

theorem lookup_absM_some {ms : Array (String × Tree)} {ix : Index} {i : Nat} (h : Indexed ms ix)
    (hi : i < ms.size) : (absM ms).lookup ms[i].1 = some ms[i].2.abs := by
  have hl : ((absM ms).map (·.1)).Nodup := by
    rw [absM_eq, List.map_map]
    exact h.nodup
  have hlen : i < (absM ms).length := by simp [absM_eq, hi]
  have := lookup_getElem hl hlen
  simpa [absM_eq] using this

theorem absM_set {ms : Array (String × Tree)} {ix : Index} {k : String} {i : Nat} (h : Indexed ms ix)
    (hi : i < ms.size) (hk : ms[i].1 = k) (t : Tree) : absM (ms.set i (k, t)) = replace (absM ms) k t.abs := by
  rw [absM_eq, absM_eq, replace]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, Array.toList_set, List.getElem_set]
  split
  · rename_i hij
    subst hij
    simp [← hk]
  · rename_i hij
    have hj : j < ms.size := by simpa using h2
    have hne : ms[j].1 ≠ k := by
      intro e
      apply hij
      have hi2 : i < (ms.toList.map (·.1)).length := by simpa using hi
      have hj2 : j < (ms.toList.map (·.1)).length := by simpa using hj
      exact (h.nodup.getElem_inj (hi := hi2) (hj := hj2)).mp (by simp [hk, e])
    simp [hne]

theorem modifyAt_eq {ms : Array (String × Tree)} {i : Nat} (hi : i < ms.size)
    (f : String × Tree → Except Why (String × Tree)) :
    modifyAt ms i f = match f ms[i] with
      | .ok p => .ok (ms.set i p)
      | .error e => .error e := by
  unfold modifyAt Array.modifyM
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  show (f ms[i] >>= fun v => pure (ms.set i v)) = _
  cases f ms[i] <;> rfl

/-! ### Agreement -/

/-- What a tree operation gives agrees with what the node operation gives: it fails where that fails, and otherwise
gives rightly indexed members that stand for what that gives. -/
@[expose] def Agrees (r : Except Why Members) (o : Option (List (String × Node))) : Prop :=
  match r with
  | .ok (ms, ix) => o = some (absM ms) ∧ TableGood ms ix
  | .error _ => o = none

theorem TableGood.push {ms : Array (String × Tree)} {ix : Index} {k : String} {t : Tree} (h : TableGood ms ix)
    (hk : ix[k]? = none) (ht : Tree.Good t) : TableGood (ms.push (k, t)) (ix.insert k ms.size) := by
  refine ⟨h.1.push hk t, fun p hp => ?_⟩
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact h.2 p hp
  · exact ht

theorem TableGood.set {ms : Array (String × Tree)} {ix : Index} {k : String} {i : Nat} {t : Tree} (h : TableGood ms ix)
    (hi : i < ms.size) (hk : ms[i].1 = k) (ht : Tree.Good t) : TableGood (ms.set i (k, t)) ix := by
  refine ⟨h.1.set hi hk t, fun p hp => ?_⟩
  rw [Array.toList_set] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact h.2 p hp
  · exact ht

theorem TableGood.member {ms : Array (String × Tree)} {ix : Index} {i : Nat} (h : TableGood ms ix) (hi : i < ms.size) :
    Tree.Good ms[i].2 :=
  h.2 ms[i] (Array.getElem_mem_toList hi)

theorem Tree.Good.table_good {kind : Kind} {ms : Array (String × Tree)} {ix : Index}
    (h : Tree.Good (.table kind ms ix)) : TableGood ms ix := by
  cases h with
  | table hidx hmem => exact ⟨hidx, hmem⟩

theorem Tree.Good.newest_good {e : Members} {older : List Members} (h : Tree.Good (.tables (e :: older))) :
    TableGood e.1 e.2 := by
  cases h with
  | tables hidx hmem => exact ⟨hidx e List.mem_cons_self, hmem e List.mem_cons_self⟩

theorem Tree.Good.tables_cons {e : Members} {older : List Members} (h : Tree.Good (.tables (e :: older)))
    {r : Members} (hr : TableGood r.1 r.2) : Tree.Good (.tables (r :: older)) := by
  cases h with
  | tables hidx hmem =>
    refine .tables (fun e' he' => ?_) (fun e' he' => ?_)
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact hr.1
      · exact hidx e' (List.mem_cons_of_mem _ he')
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact hr.2
      · exact hmem e' (List.mem_cons_of_mem _ he')

/-- Replacing the member at `i` by what `f` makes of it agrees with `o`, when it does for that member. -/
theorem agrees_modify {ms : Array (String × Tree)} {ix : Index} (h : TableGood ms ix) {i : Nat} (hi : i < ms.size)
    {f : String × Tree → Except Why (String × Tree)} {o : Option (List (String × Node))}
    (hf : match f ms[i] with
      | .ok p => p.1 = ms[i].1 ∧ Tree.Good p.2 ∧ o = some (replace (absM ms) ms[i].1 p.2.abs)
      | .error _ => o = none) :
    Agrees (match modifyAt ms i f with | .ok ms' => .ok (ms', ix) | .error e => .error e) o := by
  rw [modifyAt_eq hi]
  revert hf
  cases f ms[i] with
  | error e => exact id
  | ok p =>
    intro hf
    obtain ⟨k, t⟩ := p
    obtain ⟨hk, hg, ho⟩ := hf
    dsimp only at hk hg ho
    subst hk
    exact ⟨by rw [ho, absM_set h.1 hi rfl], h.set hi rfl hg⟩

theorem tput_agrees (n : Nat) : ∀ (ks : List String) (v : Value) {ms : Array (String × Tree)} {ix : Index},
    TableGood ms ix → Agrees (tput n ms ix ks v) (put n (absM ms) ks v)
  | [], v, ms, ix, h => rfl
  | [k], v, ms, ix, h => by
    unfold tput
    cases hk : ix[k]? with
    | some i =>
      obtain ⟨hi, rfl⟩ := h.1.present hk
      show put n (absM ms) [ms[i].1] v = none
      simp [put, lookup_absM_some h.1 hi]
    | none =>
      refine ⟨?_, h.push hk (.value v)⟩
      simp [put, lookup_absM_none h.1 hk, absM_push, abs_value]
  | k :: k' :: ks, v, ms, ix, h => by
    unfold tput
    cases hk : ix[k]? with
    | none =>
      have ih := tput_agrees n (k' :: ks) v TableGood.empty
      rw [absM_empty] at ih
      dsimp only
      rw [put.eq_3 _ _ _ _ _ (List.cons_ne_nil _ _), lookup_absM_none h.1 hk]
      revert ih
      cases tput n #[] ∅ (k' :: ks) v with
      | error e =>
        intro ih
        dsimp only [Agrees] at ih ⊢
        rw [ih]
        rfl
      | ok r =>
        obtain ⟨inner, iix⟩ := r
        intro ih
        dsimp only [Agrees] at ih ⊢
        refine ⟨?_, h.push hk (.table ih.2.1 ih.2.2)⟩
        rw [ih.1, absM_push, abs_table]
        rfl
    | some i =>
      obtain ⟨hi, rfl⟩ := h.1.present hk
      dsimp only
      apply agrees_modify h hi
      have hlook := lookup_absM_some h.1 hi
      have hgood := h.member hi
      generalize ms[i] = m at hlook hgood ⊢
      obtain ⟨key, t⟩ := m
      dsimp only at hlook hgood ⊢
      rw [put.eq_3 _ _ _ _ _ (List.cons_ne_nil _ _), hlook]
      cases t with
      | value w => rfl
      | tables es => rfl
      | table kind inner iix =>
        rw [abs_table]
        cases kind with
        | implicit => rfl
        | header => rfl
        | dotted m =>
          dsimp only
          by_cases hmn : m = n
          · subst hmn
            have ih := tput_agrees m (k' :: ks) v hgood.table_good
            simp only [ite_true]
            revert ih
            cases tput m inner iix (k' :: ks) v with
            | error e =>
              intro ih
              dsimp only [Agrees] at ih ⊢
              rw [ih]
              rfl
            | ok r =>
              obtain ⟨inner', iix'⟩ := r
              intro ih
              dsimp only [Agrees] at ih ⊢
              refine ⟨rfl, .table ih.2.1 ih.2.2, ?_⟩
              rw [ih.1, abs_table]
              rfl
          · simp only [hmn, ite_false]

theorem twithin_agrees {f : Array (String × Tree) → Index → Except Why Members}
    {g : List (String × Node) → Option (List (String × Node))}
    (hfg : ∀ {ms : Array (String × Tree)} {ix : Index}, TableGood ms ix → Agrees (f ms ix) (g (absM ms))) :
    ∀ (ks : List String) {ms : Array (String × Tree)} {ix : Index}, TableGood ms ix →
      Agrees (twithin f ks ms ix) (within g ks (absM ms))
  | [], ms, ix, h => by
    unfold twithin within
    exact hfg h
  | k :: ks, ms, ix, h => by
    unfold twithin
    cases hk : ix[k]? with
    | none =>
      show within g (k :: ks) (absM ms) = none
      rw [within, lookup_absM_none h.1 hk]
    | some i =>
      obtain ⟨hi, rfl⟩ := h.1.present hk
      dsimp only
      apply agrees_modify h hi
      have hlook := lookup_absM_some h.1 hi
      have hgood := h.member hi
      generalize ms[i] = m at hlook hgood ⊢
      obtain ⟨key, t⟩ := m
      dsimp only at hlook hgood ⊢
      rw [within, hlook]
      cases t with
      | value w => rfl
      | table kind inner iix =>
        rw [abs_table]
        dsimp only
        have ih := twithin_agrees (f := f) (g := g) hfg ks hgood.table_good
        revert ih
        cases twithin f ks inner iix with
        | error e =>
          intro ih
          dsimp only [Agrees] at ih ⊢
          rw [ih]
          rfl
        | ok r =>
          obtain ⟨inner', iix'⟩ := r
          intro ih
          dsimp only [Agrees] at ih ⊢
          refine ⟨rfl, .table ih.2.1 ih.2.2, ?_⟩
          rw [ih.1, abs_table]
          rfl
      | tables es =>
        cases es with
        | nil => rfl
        | cons e older =>
          obtain ⟨newest, nix⟩ := e
          rw [abs_tables, List.map_cons]
          dsimp only
          have ih := twithin_agrees (f := f) (g := g) hfg ks hgood.newest_good
          revert ih
          cases twithin f ks newest nix with
          | error e =>
            intro ih
            dsimp only [Agrees] at ih ⊢
            rw [ih]
            rfl
          | ok r =>
            obtain ⟨newest', nix'⟩ := r
            intro ih
            dsimp only [Agrees] at ih ⊢
            refine ⟨rfl, hgood.tables_cons (r := (newest', nix')) ih.2, ?_⟩
            rw [ih.1, abs_tables, List.map_cons]
            rfl

theorem tunderHeader_agrees {f : String → Array (String × Tree) → Index → Except Why Members}
    {g : String → List (String × Node) → Option (List (String × Node))}
    (hfg : ∀ {k : String} {ms : Array (String × Tree)} {ix : Index}, TableGood ms ix →
      Agrees (f k ms ix) (g k (absM ms))) :
    ∀ (ks : List String) {ms : Array (String × Tree)} {ix : Index}, TableGood ms ix →
      Agrees (tunderHeader f ks ms ix) (underHeader g ks (absM ms))
  | [], ms, ix, h => rfl
  | [k], ms, ix, h => by
    unfold tunderHeader underHeader
    exact hfg h
  | k :: k' :: ks, ms, ix, h => by
    unfold tunderHeader
    cases hk : ix[k]? with
    | none =>
      have ih := tunderHeader_agrees (f := f) (g := g) hfg (k' :: ks) TableGood.empty
      rw [absM_empty] at ih
      dsimp only
      rw [underHeader.eq_3 _ _ _ _ (List.cons_ne_nil _ _), lookup_absM_none h.1 hk]
      revert ih
      cases tunderHeader f (k' :: ks) #[] ∅ with
      | error e =>
        intro ih
        dsimp only [Agrees] at ih ⊢
        rw [ih]
        rfl
      | ok r =>
        obtain ⟨inner, iix⟩ := r
        intro ih
        dsimp only [Agrees] at ih ⊢
        refine ⟨?_, h.push hk (.table ih.2.1 ih.2.2)⟩
        rw [ih.1, absM_push, abs_table]
        rfl
    | some i =>
      obtain ⟨hi, rfl⟩ := h.1.present hk
      dsimp only
      apply agrees_modify h hi
      have hlook := lookup_absM_some h.1 hi
      have hgood := h.member hi
      generalize ms[i] = m at hlook hgood ⊢
      obtain ⟨key, t⟩ := m
      dsimp only at hlook hgood ⊢
      rw [underHeader.eq_3 _ _ _ _ (List.cons_ne_nil _ _), hlook]
      cases t with
      | value w => rfl
      | table kind inner iix =>
        rw [abs_table]
        dsimp only
        have ih := tunderHeader_agrees (f := f) (g := g) hfg (k' :: ks) hgood.table_good
        revert ih
        cases tunderHeader f (k' :: ks) inner iix with
        | error e =>
          intro ih
          dsimp only [Agrees] at ih ⊢
          rw [ih]
          rfl
        | ok r =>
          obtain ⟨inner', iix'⟩ := r
          intro ih
          dsimp only [Agrees] at ih ⊢
          refine ⟨rfl, .table ih.2.1 ih.2.2, ?_⟩
          rw [ih.1, abs_table]
          rfl
      | tables es =>
        cases es with
        | nil => rfl
        | cons e older =>
          obtain ⟨newest, nix⟩ := e
          rw [abs_tables, List.map_cons]
          dsimp only
          have ih := tunderHeader_agrees (f := f) (g := g) hfg (k' :: ks) hgood.newest_good
          revert ih
          cases tunderHeader f (k' :: ks) newest nix with
          | error e =>
            intro ih
            dsimp only [Agrees] at ih ⊢
            rw [ih]
            rfl
          | ok r =>
            obtain ⟨newest', nix'⟩ := r
            intro ih
            dsimp only [Agrees] at ih ⊢
            refine ⟨rfl, hgood.tables_cons (r := (newest', nix')) ih.2, ?_⟩
            rw [ih.1, abs_tables, List.map_cons]
            rfl

theorem tdefine_agrees (k : String) {ms : Array (String × Tree)} {ix : Index} (h : TableGood ms ix) :
    Agrees (tdefine k ms ix) (defineTable k (absM ms)) := by
  unfold tdefine
  cases hk : ix[k]? with
  | none =>
    refine ⟨?_, h.push hk (.table Indexed.empty (by simp))⟩
    rw [defineTable, lookup_absM_none h.1 hk, absM_push, abs_table]
    rfl
  | some i =>
    obtain ⟨hi, rfl⟩ := h.1.present hk
    dsimp only
    apply agrees_modify h hi
    have hlook := lookup_absM_some h.1 hi
    have hgood := h.member hi
    generalize ms[i] = m at hlook hgood ⊢
    obtain ⟨key, t⟩ := m
    dsimp only at hlook hgood ⊢
    rw [defineTable, hlook]
    cases t with
    | value w => rfl
    | tables es => rfl
    | table kind inner iix =>
      rw [abs_table]
      cases kind with
      | implicit =>
        refine ⟨rfl, .table hgood.table_good.1 hgood.table_good.2, ?_⟩
        rw [abs_table]
      | header => rfl
      | dotted m => rfl

theorem tappend_agrees (k : String) {ms : Array (String × Tree)} {ix : Index} (h : TableGood ms ix) :
    Agrees (tappend k ms ix) (appendTable k (absM ms)) := by
  unfold tappend
  cases hk : ix[k]? with
  | none =>
    refine ⟨?_, h.push hk (.tables (by simpa using Indexed.empty) (by simp))⟩
    rw [appendTable, lookup_absM_none h.1 hk, absM_push, abs_tables]
    rfl
  | some i =>
    obtain ⟨hi, rfl⟩ := h.1.present hk
    dsimp only
    apply agrees_modify h hi
    have hlook := lookup_absM_some h.1 hi
    have hgood := h.member hi
    generalize ms[i] = m at hlook hgood ⊢
    obtain ⟨key, t⟩ := m
    dsimp only at hlook hgood ⊢
    rw [appendTable, hlook]
    cases t with
    | value w => rfl
    | table kind inner iix =>
      rw [abs_table]
    | tables es =>
      refine ⟨rfl, ?_, ?_⟩
      · cases hgood with
        | tables hidx hmem =>
          refine .tables (fun e he => ?_) (fun e he => ?_)
          · rcases List.mem_cons.mp he with rfl | he
            · exact Indexed.empty
            · exact hidx e he
          · rcases List.mem_cons.mp he with rfl | he
            · simp
            · exact hmem e he
      · rw [abs_tables, abs_tables, List.map_cons]
        rfl

theorem tpathDepth_eq : ∀ (ks : List String) {ms : Array (String × Tree)} {ix : Index}, TableGood ms ix →
    tpathDepth ks ms ix = pathDepth ks (absM ms)
  | [], _, _, _ => rfl
  | k :: ks, ms, ix, h => by
    rw [tpathDepth, pathDepth]
    cases hk : ix[k]? with
    | none => simp [lookup_absM_none h.1 hk]
    | some i =>
      obtain ⟨hi, rfl⟩ := h.1.present hk
      have hlook := lookup_absM_some h.1 hi
      have hgood := h.member hi
      simp only [Option.bind_some, Array.getElem?_eq_getElem hi]
      rw [hlook]
      generalize ms[i] = m at hlook hgood ⊢
      obtain ⟨key, t⟩ := m
      dsimp only at hgood ⊢
      cases t with
      | value w => rfl
      | table kind inner iix =>
        rw [abs_table]
        dsimp only
        rw [tpathDepth_eq ks hgood.table_good]
      | tables es =>
        cases es with
        | nil => rfl
        | cons e older =>
          obtain ⟨newest, nix⟩ := e
          rw [abs_tables, List.map_cons]
          dsimp only
          rw [tpathDepth_eq ks hgood.newest_good]

/-! ### Values -/

theorem membersValue_eq (l : List (String × Node)) :
    Node.membersValue l = l.map fun p => (p.1, p.2.toValue) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, n⟩ := p
    simp [Node.membersValue, ih]

theorem elementsValue_eq (es : List (List (String × Node))) :
    Node.elementsValue es = es.map fun ms => Value.table (Node.membersValue ms).toArray := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Node.elementsValue, ih]

theorem toValue_abs : ∀ t : Tree, t.toValue = t.abs.toValue
  | .value v => by rw [Tree.toValue, abs_value, Node.toValue]
  | .table kind ms ix => by
    rw [Tree.toValue, abs_table, Node.toValue, membersValue_eq, absM_eq, List.map_map]
    congr 2
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp]
    rw [toValue_abs p.2]
  | .tables es => by
    rw [Tree.toValue, abs_tables, Node.toValue, elementsValue_eq, List.map_map, ← List.map_reverse]
    congr 2
    apply List.map_congr_left
    intro e he
    simp only [Function.comp, membersValue_eq, absM_eq, List.map_map]
    congr 2
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp]
    rw [toValue_abs p.2]
termination_by t => sizeOf t
decreasing_by
  · have := sizeOf_member_lt hp
    simp only [Tree.table.sizeOf_spec]
    omega
  · have := sizeOf_member_lt hp
    have := sizeOf_element_lt (List.mem_reverse.mp he)
    simp only [Tree.tables.sizeOf_spec]
    omega

theorem itemsSorted_eq (l : List Value) : itemsSorted l = l.map Value.sorted := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [itemsSorted, ih]

theorem membersSorted_eq (l : List (String × Value)) : membersSorted l = l.map fun p => (p.1, p.2.sorted) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp [membersSorted, ih]

theorem sortedF_eq : ∀ v : Value, sortedF v = v.sorted
  | .array ⟨items⟩ => by
    rw [sortedF, Value.sorted, itemsSorted_eq]
    congr 2
    apply List.map_congr_left
    intro x hx
    exact sortedF_eq x
  | .table ⟨members⟩ => by
    rw [sortedF, Value.sorted, membersSorted_eq, keyOrder]
    congr 3
    apply List.map_congr_left
    intro p hp
    rw [sortedF_eq p.2]
  | .null => by rw [sortedF.eq_def]; rfl
  | .string _ => by rw [sortedF.eq_def]; rfl
  | .integer _ => by rw [sortedF.eq_def]; rfl
  | .decimal _ => by rw [sortedF.eq_def]; rfl
  | .boolean _ => by rw [sortedF.eq_def]; rfl
termination_by v => sizeOf v
decreasing_by
  · have := List.sizeOf_lt_of_mem hx
    simp only [Value.array.sizeOf_spec, Array.mk.sizeOf_spec] at this ⊢
    omega
  · have h1 := List.sizeOf_lt_of_mem hp
    obtain ⟨a, b⟩ := p
    simp only [Value.table.sizeOf_spec, Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
    omega

theorem itemsDepth_eq (l : List Value) : itemsDepth l = (l.map Value.depth).foldr max 0 := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [itemsDepth, ih]

theorem membersDepth_eq (l : List (String × Value)) : membersDepth l = (l.map fun p => p.2.depth).foldr max 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp [membersDepth, ih]

theorem depthF_eq : ∀ v : Value, depthF v = v.depth
  | .array ⟨items⟩ => by
    rw [depthF, Value.depth, itemsDepth_eq]
    congr 2
    apply List.map_congr_left
    intro x hx
    exact depthF_eq x
  | .table ⟨members⟩ => by
    rw [depthF, Value.depth, membersDepth_eq]
    congr 2
    apply List.map_congr_left
    intro p hp
    exact depthF_eq p.2
  | .null => by rw [depthF.eq_def]; rfl
  | .string _ => by rw [depthF.eq_def]; rfl
  | .integer _ => by rw [depthF.eq_def]; rfl
  | .decimal _ => by rw [depthF.eq_def]; rfl
  | .boolean _ => by rw [depthF.eq_def]; rfl
termination_by v => sizeOf v
decreasing_by
  · have := List.sizeOf_lt_of_mem hx
    simp only [Value.array.sizeOf_spec, Array.mk.sizeOf_spec] at this ⊢
    omega
  · have h1 := List.sizeOf_lt_of_mem hp
    obtain ⟨a, b⟩ := p
    simp only [Value.table.sizeOf_spec, Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
    omega

end ExactJSON.TOML

end
