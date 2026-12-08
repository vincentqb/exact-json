module

public import ExactYAML.Grammar

/-!
The relations of `ExactYAML.Grammar` are functional: from a given input, each holds at most one value and leaves at
most one rest, for at most one of its alternatives applies there. So a text holds at most one value.
-/

public section

namespace ExactJSON.YAML

/-- Two permutations of the same members, each with strictly increasing keys, are equal. -/
theorem sorted_unique {ms s₁ s₂ : List (String × Value)} (h₁ : s₁.Perm ms) (h₂ : s₂.Perm ms)
    (k₁ : (s₁.map (·.1)).Pairwise (· < ·)) (k₂ : (s₂.map (·.1)).Pairwise (· < ·)) : s₁ = s₂ :=
  List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1)
    (fun _ _ _ _ hab hba => absurd (Std.lt_trans hab hba) Std.lt_irrefl)
    (List.pairwise_map.mp k₁) (List.pairwise_map.mp k₂) (h₁.trans h₂.symm)

/-! ### First characters -/

private theorem quoted?_head {s t r : List Char} (h : quoted? s = some (t, r)) :
    ∃ c u, s = c :: u ∧ (c = '\'' ∨ c = '"') := by
  unfold quoted? at h
  split at h
  · exact ⟨_, _, rfl, .inl rfl⟩
  · exact ⟨_, _, rfl, .inr rfl⟩
  · cases h

private theorem plain?_head {f : Bool} {s t r : List Char} (h : plain? f s = some (t, r)) :
    ∃ c u, s = c :: u ∧ plainFirst f (c :: u) = true := by
  cases s with
  | nil => cases h
  | cons c u =>
    refine ⟨c, u, rfl, ?_⟩
    simp only [plain?] at h
    split at h
    · assumption
    · cases h

private theorem plain?_quoted {f : Bool} {s t r : List Char} (h : quoted? s = some (t, r)) : plain? f s = none := by
  obtain ⟨c, u, rfl, hc⟩ := quoted?_head h
  rcases hc with rfl | rfl <;> simp [plain?, plainFirst, indicator]

private theorem plainFirst_white {f : Bool} {c : Char} {u : List Char} (h : plainFirst f (c :: u) = true) :
    white c = false := by
  simp only [plainFirst, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · simp only [nsChar, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  · simp only [beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> rfl

private theorem seqStart_head {s : List Char} (h : seqStart s = true) : ∃ u, s = '-' :: u := by
  unfold seqStart at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

private theorem plainFirst_seqStart {f : Bool} {s : List Char} (h : seqStart s = true) : plainFirst f s = false := by
  unfold seqStart at h
  split at h
  · rename_i r
    cases r with
    | nil => simp [plainFirst, indicator]
    | cons d r =>
      simp only [List.head?_cons, Option.any_some, Bool.not_eq_true'] at h
      simp [plainFirst, indicator, plainSafe, h]
  · cases h

private theorem flowNode_head {n : Int} {f : Bool} {s r : List Char} {v : Value} (h : FlowNode n f s v r) :
    ∃ c u, s = c :: u ∧ (c = '[' ∨ c = '{' ∨ c = '\'' ∨ c = '"' ∨ plainFirst f (c :: u) = true) := by
  cases h with
  | plain hp _ =>
    obtain ⟨c, u, rfl, hc⟩ := plain?_head hp
    exact ⟨c, u, rfl, .inr (.inr (.inr (.inr hc)))⟩
  | quoted hq =>
    obtain ⟨c, u, rfl, hc⟩ := quoted?_head hq
    exact ⟨c, u, rfl, .inr (.inr (hc.elim .inl fun h => .inr (.inl h)))⟩
  | emptySequence => exact ⟨_, _, rfl, .inl rfl⟩
  | sequence => exact ⟨_, _, rfl, .inl rfl⟩
  | emptyMapping => exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  | mapping => exact ⟨_, _, rfl, .inr (.inl rfl)⟩

private theorem flowNode_nil {n : Int} {f : Bool} {r : List Char} {v : Value} (h : FlowNode n f [] v r) : False := by
  obtain ⟨c, u, hs, -⟩ := flowNode_head h
  cases hs

private theorem flowNode_close {n : Int} {f : Bool} {u r : List Char} {v : Value}
    (h : FlowNode n f (']' :: u) v r) : False := by
  obtain ⟨c, u', hs, hc⟩ := flowNode_head h
  cases hs
  simp [plainFirst, indicator] at hc

private theorem flowNode_bar {n : Int} {f : Bool} {u r : List Char} {v : Value} (h : FlowNode n f ('|' :: u) v r) :
    False := by
  obtain ⟨c, u', hs, hc⟩ := flowNode_head h
  cases hs
  simp [plainFirst, indicator] at hc

private theorem flowNode_seqStart {n : Int} {f : Bool} {s r : List Char} {v : Value} (hs : seqStart s = true)
    (h : FlowNode n f s v r) : False := by
  obtain ⟨c, u, rfl, hc⟩ := flowNode_head h
  obtain ⟨u', hu⟩ := seqStart_head hs
  cases hu
  simp [plainFirst_seqStart hs] at hc

private theorem flowEntries_close {n : Int} {u r : List Char} {xs : List Value} (h : FlowEntries n (']' :: u) xs r) :
    False := by
  cases h with
  | last h _ => exact flowNode_close h
  | trailing h _ _ => exact flowNode_close h
  | cons h _ _ => exact flowNode_close h

private theorem flowPair_head {n : Int} {s r : List Char} {m : String × Value} (h : FlowPair n s m r) :
    ∃ c u, s = c :: u ∧ (c = '\'' ∨ c = '"' ∨ plainFirst true (c :: u) = true) := by
  cases h with
  | plain hp _ _ _ _ _ =>
    obtain ⟨c, u, rfl, hc⟩ := plain?_head hp
    exact ⟨c, u, rfl, .inr (.inr hc)⟩
  | quoted hq _ _ =>
    obtain ⟨c, u, rfl, hc⟩ := quoted?_head hq
    exact ⟨c, u, rfl, hc.elim .inl fun h => .inr (.inl h)⟩

private theorem flowPairs_close {n : Int} {u r : List Char} {ms : List (String × Value)}
    (h : FlowPairs n ('}' :: u) ms r) : False := by
  have key : ∀ {m t}, FlowPair n ('}' :: u) m t → False := fun h => by
    obtain ⟨c, u', hs, hc⟩ := flowPair_head h
    cases hs
    simp [plainFirst, indicator] at hc
  cases h with
  | last h _ => exact key h
  | trailing h _ _ => exact key h
  | cons h _ _ => exact key h

private theorem blockKey?_head {s t : List Char} {k : String} (h : blockKey? s = some (k, t)) :
    ∃ c u, s = c :: u ∧ (c = '\'' ∨ c = '"' ∨ plainFirst false (c :: u) = true) := by
  unfold blockKey? at h
  cases hq : quoted? s with
  | some p =>
    obtain ⟨c, u, rfl, hc⟩ := quoted?_head hq
    exact ⟨c, u, rfl, hc.elim .inl fun h => .inr (.inl h)⟩
  | none =>
    cases hp : plain? false s with
    | none => rw [hq, hp] at h; cases h
    | some p =>
      obtain ⟨c, u, rfl, hc⟩ := plain?_head hp
      exact ⟨c, u, rfl, .inr (.inr hc)⟩

private theorem blockKey?_white {s t : List Char} {k : String} (h : blockKey? s = some (k, t)) :
    ∃ c u, s = c :: u ∧ white c = false := by
  obtain ⟨c, u, rfl, hc⟩ := blockKey?_head h
  refine ⟨c, u, rfl, ?_⟩
  rcases hc with rfl | rfl | hc
  · rfl
  · rfl
  · exact plainFirst_white hc

private theorem blockKey?_bar {u t : List Char} {k : String} (h : blockKey? ('|' :: u) = some (k, t)) : False := by
  obtain ⟨c, u', hs, hc⟩ := blockKey?_head h
  cases hs
  simp [plainFirst, indicator] at hc

private theorem blockKey?_seqStart {s t : List Char} {k : String} (hs : seqStart s = true)
    (h : blockKey? s = some (k, t)) : False := by
  obtain ⟨c, u, rfl, hc⟩ := blockKey?_head h
  obtain ⟨u', hu⟩ := seqStart_head hs
  cases hu
  simp [plainFirst_seqStart hs] at hc

/-- A flow node out of a flow collection, where a block key is, leaves what the key leaves: the same `quoted?` or
`plain? false` reads both. -/
private theorem flowNode_blockKey {m : Int} {d t u : List Char} {key : String} {v : Value}
    (hk : blockKey? d = some (key, t)) (h : FlowNode m false d v u) : u = t := by
  cases h with
  | plain hp _ =>
    unfold blockKey? at hk
    cases hq : quoted? d with
    | some p =>
      obtain ⟨_, _⟩ := p
      rw [plain?_quoted hq] at hp
      cases hp
    | none =>
      rw [hq, hp] at hk
      simp only at hk
      split at hk
      · cases hk
        rfl
      · cases hk
  | quoted hq =>
    unfold blockKey? at hk
    rw [hq] at hk
    cases hk
    rfl
  | _ =>
    obtain ⟨c, u', hs, hc⟩ := blockKey?_head hk
    cases hs
    simp [plainFirst, indicator] at hc

/-! ### Line ends and indentation -/

private theorem linePrefix?_some {n : Int} {s t : List Char} (h : linePrefix? n s = some t) :
    t = s.dropWhile white ∧ n ≤ indentOf s := by
  unfold linePrefix? at h
  split at h
  · cases h
    exact ⟨rfl, ‹_›⟩
  · cases h

private theorem restOfLine?_head {sol : Bool} {s r u : List Char} {c : Char} (h : restOfLine? sol s = some r)
    (hs : s.dropWhile white = c :: u) : c = '#' ∨ c = '\n' ∨ c = '\r' := by
  unfold restOfLine? at h
  rw [hs] at h
  split at h
  · rename_i heq
    exact .inl (List.cons.inj heq).1
  · simp only [lineEnd?] at h
    unfold lineBreak? at h
    split at h
    · rename_i heq
      exact .inr (.inr (List.cons.inj heq).1)
    · rename_i heq
      exact .inr (.inr (List.cons.inj heq).1)
    · rename_i heq
      exact .inr (.inl (List.cons.inj heq).1)
    · cases h

private theorem restOfLine?_colon {sol : Bool} {t u r : List Char} (hd : t.dropWhile white = ':' :: u)
    (h : restOfLine? sol t = some r) : False := by
  rcases restOfLine?_head h hd with h | h | h <;> cases h

private theorem flowNode_restOfLine {m : Int} {f sol : Bool} {s u t : List Char} {v : Value}
    (hf : FlowNode m f (s.dropWhile white) v u) (hr : restOfLine? sol s = some t) : False := by
  cases hd : s.dropWhile white with
  | nil =>
    rw [hd] at hf
    exact flowNode_nil hf
  | cons c u' =>
    rw [hd] at hf
    obtain ⟨c', u'', hcu, hc⟩ := flowNode_head hf
    cases hcu
    rcases restOfLine?_head hr hd with rfl | rfl | rfl <;>
      simp [plainFirst, indicator, nsChar, nbChar, breakChar] at hc

private theorem dropWhile_white_eq (s : List Char) : s.dropWhile white = (s.drop (indentOf s)).dropWhile white := by
  induction s with
  | nil => rfl
  | cons c t ih =>
    by_cases hc : c = ' '
    · subst hc
      have : indentOf (' ' :: t) = indentOf t + 1 := by simp [indentOf]
      rw [this, List.drop_succ_cons, ← ih]
      simp [white]
    · have : indentOf (c :: t) = 0 := by simp [indentOf, hc]
      rw [this, List.drop_zero]

private theorem dropWhile_white_of_drop {s u : List Char} {c : Char} (h : s.drop (indentOf s) = c :: u)
    (hc : white c = false) : s.dropWhile white = c :: u := by
  rw [dropWhile_white_eq, h, List.dropWhile_cons_of_neg (by simp [hc])]

private theorem mapFrom_key {k : Nat} {s r : List Char} {ms : List (String × Value)} (h : MapFrom k s ms r) :
    ∃ key t u, blockKey? s = some (key, t) ∧ t.dropWhile white = ':' :: u := by
  cases h with
  | last he _ => cases he with | mk hk hd _ _ => exact ⟨_, _, _, hk, hd⟩
  | cons he _ _ => cases he with | mk hk hd _ _ => exact ⟨_, _, _, hk, hd⟩

/-! ### Exclusive alternatives

Each `a_b` refutes the premises of the alternatives `a` and `b` of `BlockLines` at one input, or, for `node`, of
`SeqEntry`.
-/

private theorem literal_sequence {m : Int} {s t : List Char} (hp : linePrefix? m s = some ('|' :: t))
    (hs : seqStart (s.drop (indentOf s)) = true) : False := by
  obtain ⟨h1, -⟩ := linePrefix?_some hp
  obtain ⟨u, hu⟩ := seqStart_head hs
  rw [dropWhile_white_of_drop hu rfl] at h1
  cases h1

private theorem literal_mapping {m : Int} {k : Nat} {s t r : List Char} {ms : List (String × Value)}
    (hp : linePrefix? m s = some ('|' :: t)) (hm : MapFrom k (s.drop (indentOf s)) ms r) : False := by
  obtain ⟨h1, -⟩ := linePrefix?_some hp
  obtain ⟨key, t', u, hk, -⟩ := mapFrom_key hm
  obtain ⟨c, u', hcu, hw⟩ := blockKey?_white hk
  rw [dropWhile_white_of_drop hcu hw] at h1
  cases h1
  rw [hcu] at hk
  exact blockKey?_bar hk

/-- The premise of `BlockLines.empty`. -/
private abbrev EmptyNode (n : Int) (out : Bool) (s : List Char) : Prop :=
  s = [] ∨ (indentOf s : Int) ≤ n ∧ ¬(out = true ∧ (indentOf s : Int) = n ∧ seqStart (s.drop (indentOf s)) = true)

private theorem literal_empty {n : Int} {out : Bool} {s t : List Char} (hp : linePrefix? (n + 1) s = some ('|' :: t))
    (he : EmptyNode n out s) : False := by
  obtain ⟨h1, h2⟩ := linePrefix?_some hp
  rcases he with rfl | ⟨h3, -⟩
  · cases h1
  · omega

private theorem sequence_mapping {k : Nat} {s r : List Char} {ms : List (String × Value)} (hs : seqStart s = true)
    (hm : MapFrom k s ms r) : False := by
  obtain ⟨key, t, u, hk, -⟩ := mapFrom_key hm
  exact blockKey?_seqStart hs hk

private theorem sequence_flow {m m' : Int} {f : Bool} {s t u : List Char} {v : Value}
    (hs : seqStart (s.drop (indentOf s)) = true) (hp : linePrefix? m s = some t) (hf : FlowNode m' f t v u) :
    False := by
  obtain ⟨h1, -⟩ := linePrefix?_some hp
  obtain ⟨u', hu⟩ := seqStart_head hs
  rw [dropWhile_white_of_drop hu rfl] at h1
  subst h1
  rw [hu] at hs
  exact flowNode_seqStart hs hf

private theorem sequence_empty {n : Int} {out : Bool} {s : List Char} (hs : seqStart (s.drop (indentOf s)) = true)
    (hi : n + (if out then 0 else 1) ≤ indentOf s) (he : EmptyNode n out s) : False := by
  rcases he with rfl | ⟨h3, h4⟩
  · cases hs
  · cases out
    · simp only [Bool.false_eq_true, ite_false] at hi
      omega
    · simp only [ite_true, Int.add_zero] at hi
      exact h4 ⟨rfl, by omega, hs⟩

private theorem mapping_flow {m m' : Int} {k : Nat} {s r t u w : List Char} {ms : List (String × Value)} {v : Value}
    (hm : MapFrom k (s.drop (indentOf s)) ms r) (hp : linePrefix? m s = some t) (hf : FlowNode m' false t v u)
    (hr : restOfLine? false u = some w) : False := by
  obtain ⟨h1, -⟩ := linePrefix?_some hp
  obtain ⟨key, t', u', hk, hd⟩ := mapFrom_key hm
  obtain ⟨c, u'', hcu, hw⟩ := blockKey?_white hk
  rw [dropWhile_white_of_drop hcu hw, ← hcu] at h1
  subst h1
  obtain rfl := flowNode_blockKey hk hf
  exact restOfLine?_colon hd hr

private theorem mapping_empty {n : Int} {out : Bool} {k : Nat} {s r : List Char} {ms : List (String × Value)}
    (hi : n + 1 ≤ indentOf s) (hm : MapFrom k (s.drop (indentOf s)) ms r) (he : EmptyNode n out s) : False := by
  rcases he with rfl | ⟨h3, -⟩
  · obtain ⟨key, t, u, hk, -⟩ := mapFrom_key hm
    cases hk
  · omega

private theorem flow_empty {n m : Int} {out f : Bool} {s t u : List Char} {v : Value}
    (hp : linePrefix? (n + 1) s = some t) (hf : FlowNode m f t v u) (he : EmptyNode n out s) : False := by
  obtain ⟨h1, h2⟩ := linePrefix?_some hp
  rcases he with rfl | ⟨h3, -⟩
  · subst h1
    exact flowNode_nil hf
  · omega

private theorem sequence_node {k : Nat} {out : Bool} {s r : List Char} {v : Value}
    (hs : seqStart (s.drop (indentOf s)) = true) (hb : BlockAfter k out s v r) : False := by
  obtain ⟨u, hu⟩ := seqStart_head hs
  have hd := dropWhile_white_of_drop hu rfl
  cases hb with
  | literal _ hd' _ =>
    rw [hd] at hd'
    cases hd'
  | flow _ hf _ =>
    rw [hd] at hf
    rw [hu] at hs
    exact flowNode_seqStart hs hf
  | lines hr _ => rcases restOfLine?_head hr hd with h | h | h <;> cases h

private theorem mapping_node {k k' : Nat} {out : Bool} {s r r' : List Char} {ms : List (String × Value)} {v : Value}
    (hm : MapFrom k' (s.drop (indentOf s)) ms r) (hb : BlockAfter k out s v r') : False := by
  obtain ⟨key, t, u, hk, hdc⟩ := mapFrom_key hm
  obtain ⟨c, u', hcu, hw⟩ := blockKey?_white hk
  have hd := dropWhile_white_of_drop hcu hw
  cases hb with
  | literal _ hd' _ =>
    rw [hd] at hd'
    cases hd'
    rw [hcu] at hk
    exact blockKey?_bar hk
  | flow _ hf hr =>
    rw [hd, ← hcu] at hf
    obtain rfl := flowNode_blockKey hk hf
    exact restOfLine?_colon hdc hr
  | lines hr _ =>
    obtain ⟨c', u'', hcu', hc⟩ := blockKey?_head hk
    rw [hcu] at hcu'
    cases hcu'
    rcases restOfLine?_head hr hd with rfl | rfl | rfl <;>
      simp [plainFirst, indicator, nsChar, nbChar, breakChar] at hc

/-! ### The relations are functional -/

mutual

private theorem flowNode_unique : ∀ {n : Int} {f : Bool} {s : List Char} {v : Value} {r : List Char},
    FlowNode n f s v r → ∀ {v' : Value} {r' : List Char}, FlowNode n f s v' r' → v = v' ∧ r = r'
  | _, _, _, _, _, .plain hp hv => fun h' => by
    cases h' with
    | plain hp' hv' =>
      rw [hp] at hp'
      cases hp'
      rw [hv] at hv'
      cases hv'
      exact ⟨rfl, rfl⟩
    | quoted hq => rw [plain?_quoted hq] at hp; cases hp
    | _ => simp [plain?, plainFirst, indicator] at hp
  | _, _, _, _, _, .quoted hq => fun h' => by
    cases h' with
    | plain hp' _ => rw [plain?_quoted hq] at hp'; cases hp'
    | quoted hq' =>
      rw [hq] at hq'
      cases hq'
      exact ⟨rfl, rfl⟩
    | _ => cases hq
  | _, _, _, _, _, .emptySequence he => fun h' => by
    cases h' with
    | plain hp' _ => simp [plain?, plainFirst, indicator] at hp'
    | quoted hq' => cases hq'
    | emptySequence he' =>
      rw [he] at he'
      cases he'
      exact ⟨rfl, rfl⟩
    | sequence hs' =>
      rw [he] at hs'
      exact (flowEntries_close hs').elim
  | _, _, _, _, _, .sequence hs => fun h' => by
    have ih := @flowEntries_unique _ _ _ _ hs
    cases h' with
    | plain hp' _ => simp [plain?, plainFirst, indicator] at hp'
    | quoted hq' => cases hq'
    | emptySequence he' =>
      rw [he'] at hs
      exact (flowEntries_close hs).elim
    | sequence hs' =>
      obtain ⟨rfl, rfl⟩ := ih hs'
      exact ⟨rfl, rfl⟩
  | _, _, _, _, _, .emptyMapping he => fun h' => by
    cases h' with
    | plain hp' _ => simp [plain?, plainFirst, indicator] at hp'
    | quoted hq' => cases hq'
    | emptyMapping he' =>
      rw [he] at he'
      cases he'
      exact ⟨rfl, rfl⟩
    | mapping hs' _ _ =>
      rw [he] at hs'
      exact (flowPairs_close hs').elim
  | _, _, _, _, _, .mapping hs hperm hsort => fun h' => by
    have ih := @flowPairs_unique _ _ _ _ hs
    cases h' with
    | plain hp' _ => simp [plain?, plainFirst, indicator] at hp'
    | quoted hq' => cases hq'
    | emptyMapping he' =>
      rw [he'] at hs
      exact (flowPairs_close hs).elim
    | mapping hs' hperm' hsort' =>
      obtain ⟨rfl, rfl⟩ := ih hs'
      rw [sorted_unique hperm hperm' hsort hsort']
      exact ⟨rfl, rfl⟩

private theorem flowEntries_unique : ∀ {n : Int} {s : List Char} {xs : List Value} {r : List Char},
    FlowEntries n s xs r → ∀ {xs' : List Value} {r' : List Char}, FlowEntries n s xs' r' → xs = xs' ∧ r = r'
  | _, _, _, _, .last hx ht => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hx
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      exact ⟨rfl, rfl⟩
    | trailing hx' ht' _ =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | cons hx' ht' _ =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
  | _, _, _, _, .trailing hx ht hu => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hx
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | trailing hx' ht' hu' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu] at hu'
      cases hu'
      exact ⟨rfl, rfl⟩
    | cons hx' ht' hs' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu] at hs'
      exact (flowEntries_close hs').elim
  | _, _, _, _, .cons hx ht hs => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hx
    have ih' := @flowEntries_unique _ _ _ _ hs
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | trailing hx' ht' hu' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu'] at hs
      exact (flowEntries_close hs).elim
    | cons hx' ht' hs' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      obtain ⟨rfl, rfl⟩ := ih' hs'
      exact ⟨rfl, rfl⟩

private theorem flowPairs_unique : ∀ {n : Int} {s : List Char} {ms : List (String × Value)} {r : List Char},
    FlowPairs n s ms r → ∀ {ms' : List (String × Value)} {r' : List Char}, FlowPairs n s ms' r' → ms = ms' ∧ r = r'
  | _, _, _, _, .last hx ht => fun h' => by
    have ih := @flowPair_unique _ _ _ _ hx
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      exact ⟨rfl, rfl⟩
    | trailing hx' ht' _ =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | cons hx' ht' _ =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
  | _, _, _, _, .trailing hx ht hu => fun h' => by
    have ih := @flowPair_unique _ _ _ _ hx
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | trailing hx' ht' hu' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu] at hu'
      cases hu'
      exact ⟨rfl, rfl⟩
    | cons hx' ht' hs' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu] at hs'
      exact (flowPairs_close hs').elim
  | _, _, _, _, .cons hx ht hs => fun h' => by
    have ih := @flowPair_unique _ _ _ _ hx
    have ih' := @flowPairs_unique _ _ _ _ hs
    cases h' with
    | last hx' ht' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
    | trailing hx' ht' hu' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      rw [hu'] at hs
      exact (flowPairs_close hs).elim
    | cons hx' ht' hs' =>
      obtain ⟨rfl, rfl⟩ := ih hx'
      rw [ht] at ht'
      cases ht'
      obtain ⟨rfl, rfl⟩ := ih' hs'
      exact ⟨rfl, rfl⟩

private theorem flowPair_unique : ∀ {n : Int} {s : List Char} {m : String × Value} {r : List Char},
    FlowPair n s m r → ∀ {m' : String × Value} {r' : List Char}, FlowPair n s m' r' → m = m' ∧ r = r'
  | _, _, _, _, .plain hp hk hc _ hx hv => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hv
    cases h' with
    | plain hp' hk' hc' _ hx' hv' =>
      rw [hp] at hp'
      cases hp'
      rw [hk] at hk'
      cases hk'
      rw [hc] at hc'
      cases hc'
      rw [hx] at hx'
      cases hx'
      obtain ⟨rfl, rfl⟩ := ih hv'
      exact ⟨rfl, rfl⟩
    | quoted hq' _ _ => rw [plain?_quoted hq'] at hp; cases hp
  | _, _, _, _, .quoted hq hc hv => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hv
    cases h' with
    | plain hp' _ _ _ _ _ => rw [plain?_quoted hq] at hp'; cases hp'
    | quoted hq' hc' hv' =>
      rw [hq] at hq'
      cases hq'
      rw [hc] at hc'
      cases hc'
      obtain ⟨rfl, rfl⟩ := ih hv'
      exact ⟨rfl, rfl⟩

private theorem blockAfter_unique : ∀ {n : Int} {out : Bool} {s : List Char} {v : Value} {r : List Char},
    BlockAfter n out s v r → ∀ {v' : Value} {r' : List Char}, BlockAfter n out s v' r' → v = v' ∧ r = r'
  | _, _, _, _, _, .literal _ hd hl => fun h' => by
    cases h' with
    | literal _ hd' hl' =>
      rw [hd] at hd'
      cases hd'
      rw [hl] at hl'
      cases hl'
      exact ⟨rfl, rfl⟩
    | flow _ hf' _ =>
      rw [hd] at hf'
      exact (flowNode_bar hf').elim
    | lines hr' _ => rcases restOfLine?_head hr' hd with h | h | h <;> cases h
  | _, _, _, _, _, .flow _ hf hr => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hf
    cases h' with
    | literal _ hd' _ =>
      rw [hd'] at hf
      exact (flowNode_bar hf).elim
    | flow _ hf' hr' =>
      obtain ⟨rfl, rfl⟩ := ih hf'
      rw [hr] at hr'
      cases hr'
      exact ⟨rfl, rfl⟩
    | lines hr' _ => exact (flowNode_restOfLine hf hr').elim
  | _, _, _, _, _, .lines hr hb => fun h' => by
    have ih := @blockLines_unique _ _ _ _ _ hb
    cases h' with
    | literal _ hd' _ => rcases restOfLine?_head hr hd' with h | h | h <;> cases h
    | flow _ hf' _ => exact (flowNode_restOfLine hf' hr).elim
    | lines hr' hb' =>
      rw [hr] at hr'
      cases hr'
      exact ih hb'

private theorem blockLines_unique : ∀ {n : Int} {out : Bool} {s : List Char} {v : Value} {r : List Char},
    BlockLines n out s v r → ∀ {v' : Value} {r' : List Char}, BlockLines n out s v' r' → v = v' ∧ r = r'
  | _, _, _, _, _, .literal hp hl => fun h' => by
    cases h' with
    | literal hp' hl' =>
      rw [hp] at hp'
      cases hp'
      rw [hl] at hl'
      cases hl'
      exact ⟨rfl, rfl⟩
    | sequence hs' _ _ => exact (literal_sequence hp hs').elim
    | mapping _ hm' _ _ => exact (literal_mapping hp hm').elim
    | flow hp' hf' _ =>
      rw [hp] at hp'
      cases hp'
      exact (flowNode_bar hf').elim
    | empty he' => exact (literal_empty hp he').elim
  | _, _, _, _, _, .sequence hs hi hf => fun h' => by
    have ih := @seqFrom_unique _ _ _ _ hf
    cases h' with
    | literal hp' _ => exact (literal_sequence hp' hs).elim
    | sequence _ _ hf' =>
      obtain ⟨rfl, rfl⟩ := ih hf'
      exact ⟨rfl, rfl⟩
    | mapping _ hm' _ _ => exact (sequence_mapping hs hm').elim
    | flow hp' hf' _ => exact (sequence_flow hs hp' hf').elim
    | empty he' => exact (sequence_empty hs hi he').elim
  | _, _, _, _, _, .mapping hi hm hperm hsort => fun h' => by
    have ih := @mapFrom_unique _ _ _ _ hm
    cases h' with
    | literal hp' _ => exact (literal_mapping hp' hm).elim
    | sequence hs' _ _ => exact (sequence_mapping hs' hm).elim
    | mapping _ hm' hperm' hsort' =>
      obtain ⟨rfl, rfl⟩ := ih hm'
      rw [sorted_unique hperm hperm' hsort hsort']
      exact ⟨rfl, rfl⟩
    | flow hp' hf' hr' => exact (mapping_flow hm hp' hf' hr').elim
    | empty he' => exact (mapping_empty hi hm he').elim
  | _, _, _, _, _, .flow hp hf hr => fun h' => by
    have ih := @flowNode_unique _ _ _ _ _ hf
    cases h' with
    | literal hp' _ =>
      rw [hp'] at hp
      cases hp
      exact (flowNode_bar hf).elim
    | sequence hs' _ _ => exact (sequence_flow hs' hp hf).elim
    | mapping _ hm' _ _ => exact (mapping_flow hm' hp hf hr).elim
    | flow hp' hf' hr' =>
      rw [hp] at hp'
      cases hp'
      obtain ⟨rfl, rfl⟩ := ih hf'
      rw [hr] at hr'
      cases hr'
      exact ⟨rfl, rfl⟩
    | empty he' => exact (flow_empty hp hf he').elim
  | _, _, _, _, _, .empty he => fun h' => by
    cases h' with
    | literal hp' _ => exact (literal_empty hp' he).elim
    | sequence hs' hi' _ => exact (sequence_empty hs' hi' he).elim
    | mapping hi' hm' _ _ => exact (mapping_empty hi' hm' he).elim
    | flow hp' hf' _ => exact (flow_empty hp' hf' he).elim
    | empty _ => exact ⟨rfl, rfl⟩

private theorem seqFrom_unique : ∀ {k : Nat} {s : List Char} {xs : List Value} {r : List Char},
    SeqFrom k s xs r → ∀ {xs' : List Value} {r' : List Char}, SeqFrom k s xs' r' → xs = xs' ∧ r = r'
  | _, _, _, _, .last he hn => fun h' => by
    have ih := @seqEntry_unique _ _ _ _ he
    cases h' with
    | last he' _ =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact ⟨rfl, rfl⟩
    | cons he' hi' hs' _ =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact (hn ⟨hi', hs'⟩).elim
  | _, _, _, _, .cons he hi hs hf => fun h' => by
    have ih := @seqEntry_unique _ _ _ _ he
    have ih' := @seqFrom_unique _ _ _ _ hf
    cases h' with
    | last he' hn' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact (hn' ⟨hi, hs⟩).elim
    | cons he' _ _ hf' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      obtain ⟨rfl, rfl⟩ := ih' hf'
      exact ⟨rfl, rfl⟩

private theorem seqEntry_unique : ∀ {k : Nat} {s : List Char} {v : Value} {r : List Char},
    SeqEntry k s v r → ∀ {v' : Value} {r' : List Char}, SeqEntry k s v' r' → v = v' ∧ r = r'
  | _, _, _, _, .sequence _ hs hf => fun h' => by
    have ih := @seqFrom_unique _ _ _ _ hf
    cases h' with
    | sequence _ _ hf' =>
      obtain ⟨rfl, rfl⟩ := ih hf'
      exact ⟨rfl, rfl⟩
    | mapping _ hm' _ _ => exact (sequence_mapping hs hm').elim
    | node hb' => exact (sequence_node hs hb').elim
  | _, _, _, _, .mapping _ hm hperm hsort => fun h' => by
    have ih := @mapFrom_unique _ _ _ _ hm
    cases h' with
    | sequence _ hs' _ => exact (sequence_mapping hs' hm).elim
    | mapping _ hm' hperm' hsort' =>
      obtain ⟨rfl, rfl⟩ := ih hm'
      rw [sorted_unique hperm hperm' hsort hsort']
      exact ⟨rfl, rfl⟩
    | node hb' => exact (mapping_node hm hb').elim
  | _, _, _, _, .node hb => fun h' => by
    have ih := @blockAfter_unique _ _ _ _ _ hb
    cases h' with
    | sequence _ hs' _ => exact (sequence_node hs' hb).elim
    | mapping _ hm' _ _ => exact (mapping_node hm' hb).elim
    | node hb' => exact ih hb'

private theorem mapFrom_unique : ∀ {k : Nat} {s : List Char} {ms : List (String × Value)} {r : List Char},
    MapFrom k s ms r → ∀ {ms' : List (String × Value)} {r' : List Char}, MapFrom k s ms' r' → ms = ms' ∧ r = r'
  | _, _, _, _, .last he hn => fun h' => by
    have ih := @mapEntry_unique _ _ _ _ he
    cases h' with
    | last he' _ =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact ⟨rfl, rfl⟩
    | cons he' hl' _ =>
      obtain ⟨rfl, rfl⟩ := ih he'
      rw [hn] at hl'
      cases hl'
  | _, _, _, _, .cons he hl hf => fun h' => by
    have ih := @mapEntry_unique _ _ _ _ he
    have ih' := @mapFrom_unique _ _ _ _ hf
    cases h' with
    | last he' hn' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      rw [hn'] at hl
      cases hl
    | cons he' hl' hf' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      rw [hl] at hl'
      cases hl'
      obtain ⟨rfl, rfl⟩ := ih' hf'
      exact ⟨rfl, rfl⟩

private theorem mapEntry_unique : ∀ {k : Nat} {s : List Char} {m : String × Value} {r : List Char},
    MapEntry k s m r → ∀ {m' : String × Value} {r' : List Char}, MapEntry k s m' r' → m = m' ∧ r = r'
  | _, _, _, _, .mk hk hd _ hb => fun h' => by
    have ih := @blockAfter_unique _ _ _ _ _ hb
    cases h' with
    | mk hk' hd' _ hb' =>
      rw [hk] at hk'
      cases hk'
      rw [hd] at hd'
      cases hd'
      obtain ⟨rfl, rfl⟩ := ih hb'
      exact ⟨rfl, rfl⟩

end

/-- A flow node holds at most one value and leaves one rest. -/
theorem FlowNode.unique {n : Int} {inFlow : Bool} {s r r' : List Char} {v v' : Value}
    (h : FlowNode n inFlow s v r) (h' : FlowNode n inFlow s v' r') : v = v' ∧ r = r' :=
  flowNode_unique h h'

/-- The entries of a flow sequence hold at most one list of values and leave one rest. -/
theorem FlowEntries.unique {n : Int} {s r r' : List Char} {xs xs' : List Value}
    (h : FlowEntries n s xs r) (h' : FlowEntries n s xs' r') : xs = xs' ∧ r = r' :=
  flowEntries_unique h h'

/-- The entries of a flow mapping hold at most one list of members and leave one rest. -/
theorem FlowPairs.unique {n : Int} {s r r' : List Char} {ms ms' : List (String × Value)}
    (h : FlowPairs n s ms r) (h' : FlowPairs n s ms' r') : ms = ms' ∧ r = r' :=
  flowPairs_unique h h'

/-- An entry of a flow mapping holds at most one member and leaves one rest. -/
theorem FlowPair.unique {n : Int} {s r r' : List Char} {m m' : String × Value}
    (h : FlowPair n s m r) (h' : FlowPair n s m' r') : m = m' ∧ r = r' :=
  flowPair_unique h h'

/-- The node after a block indicator holds at most one value and leaves one rest. -/
theorem BlockAfter.unique {n : Int} {out : Bool} {s r r' : List Char} {v v' : Value}
    (h : BlockAfter n out s v r) (h' : BlockAfter n out s v' r') : v = v' ∧ r = r' :=
  blockAfter_unique h h'

/-- The node on the lines after a block indicator holds at most one value and leaves one rest. -/
theorem BlockLines.unique {n : Int} {out : Bool} {s r r' : List Char} {v v' : Value}
    (h : BlockLines n out s v r) (h' : BlockLines n out s v' r') : v = v' ∧ r = r' :=
  blockLines_unique h h'

/-- A block sequence holds at most one list of values and leaves one rest. -/
theorem SeqFrom.unique {k : Nat} {s r r' : List Char} {xs xs' : List Value}
    (h : SeqFrom k s xs r) (h' : SeqFrom k s xs' r') : xs = xs' ∧ r = r' :=
  seqFrom_unique h h'

/-- The node of a block sequence entry holds at most one value and leaves one rest. -/
theorem SeqEntry.unique {k : Nat} {s r r' : List Char} {v v' : Value}
    (h : SeqEntry k s v r) (h' : SeqEntry k s v' r') : v = v' ∧ r = r' :=
  seqEntry_unique h h'

/-- A block mapping holds at most one list of members and leaves one rest. -/
theorem MapFrom.unique {k : Nat} {s r r' : List Char} {ms ms' : List (String × Value)}
    (h : MapFrom k s ms r) (h' : MapFrom k s ms' r') : ms = ms' ∧ r = r' :=
  mapFrom_unique h h'

/-- An entry of a block mapping holds at most one member and leaves one rest. -/
theorem MapEntry.unique {k : Nat} {s r r' : List Char} {m m' : String × Value}
    (h : MapEntry k s m r) (h' : MapEntry k s m' r') : m = m' ∧ r = r' :=
  mapEntry_unique h h'

/-- A document holds at most one value. -/
theorem Document.unique {s : List Char} {v v' : Value} (h : Document s v) (h' : Document s v') : v = v' := by
  cases h with
  | explicit hm hb _ =>
    cases h' with
    | explicit _ hb' _ => exact (blockAfter_unique hb hb').1
    | bare _ hm' _ _ =>
      rw [hm] at hm'
      cases hm'
  | bare _ hm hb _ =>
    cases h' with
    | explicit hm' _ _ =>
      rw [hm] at hm'
      cases hm'
    | bare _ _ hb' _ => exact (blockLines_unique hb hb').1

/-- A YAML text holds at most one value. -/
theorem Text.unique {cs : List Char} {v v' : Value} (h : Text cs v) (h' : Text cs v') : v = v' :=
  Document.unique h.1 h'.1

end ExactJSON.YAML

end
