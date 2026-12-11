module

public import Solution.ExactJSON.TOML.Model

/-!
The reader of `ExactTOML.Read` computes, at each position, what the model of `ExactTOML.Model` computes on the rest of
the text from there: the same values, stopping where the model stops, and refusing the text where the model refuses
it, for the same reason (`text_rest`). Each function of the reader is matched with the model's function by a lemma
that maps positions to their rests: a lexical function by the lemmas of `ExactTOML.Lex`, which match it with the
function of `ExactTOML.Grammar`, and a function of the parser by the lemmas below, which follow the two functions
together, case by case, through the same recursion.
-/

@[expose] public section

namespace ExactJSON.TOML

open String

variable {s : Slice}

/-- A failure of the reader as one of the model: at the rest of the text from its position. -/
def Fail.toModel (f : Fail s) : Model.Fail := ⟨f.pos.rest, f.problem⟩

/-- Names, each with its position, as names, each with the rest of the text from it. -/
def names (ps : List (String × s.Pos)) : List (String × List Char) := ps.map fun x => (x.1, x.2.rest)

theorem names_fst (ps : List (String × s.Pos)) : (names ps).map (·.1) = ps.map (·.1) := by
  simp [names]

theorem names_length (ps : List (String × s.Pos)) : (names ps).length = ps.length := List.length_map _

/-- Where the reader reads a value, the model reads one that it matches. -/
theorem sim_ok {α β γ : Type} {x : Except (Fail s) α} {y : Except Model.Fail β} {f : α → γ} {g : β → γ}
    (e : (x.mapError Fail.toModel).map f = y.map g) {a : α} (hx : x = .ok a) : ∃ b, y = .ok b ∧ g b = f a := by
  subst hx
  cases y with
  | error e' => simp [Except.map, Except.mapError] at e
  | ok b => exact ⟨b, rfl, by simp [Except.map, Except.mapError] at e; exact e.symm⟩

/-- Where the reader refuses, the model refuses at the rest of the reader's position. -/
theorem sim_error {α β γ : Type} {x : Except (Fail s) α} {y : Except Model.Fail β} {f : α → γ} {g : β → γ}
    (e : (x.mapError Fail.toModel).map f = y.map g) {e₁ : Fail s} (hx : x = .error e₁) :
    y = .error e₁.toModel := by
  subst hx
  cases y with
  | error e' => simp [Except.map, Except.mapError] at e; rw [e]
  | ok b => simp [Except.map, Except.mapError] at e

theorem simpleKey?_of_some {p r : s.Pos} {k : String} (h : simpleKeyAt? p = some (k, r)) :
    simpleKey? p.rest = some (k, r.rest) := by
  have := simpleKeyAt?_rest p
  rw [h] at this
  exact this.symm

theorem simpleKey?_of_none {p : s.Pos} (h : simpleKeyAt? p = none) : simpleKey? p.rest = none := by
  have := simpleKeyAt?_rest p
  rw [h] at this
  exact this.symm

theorem scalar?_of_some {p r : s.Pos} {v : Value} (h : scalarAt? p = some (v, r)) :
    scalar? p.rest = some (v, r.rest) := by
  have := scalarAt?_rest p
  rw [h] at this
  exact this.symm

theorem scalar?_of_none {p : s.Pos} (h : scalarAt? p = none) : scalar? p.rest = none := by
  have := scalarAt?_rest p
  rw [h] at this
  exact this.symm

theorem endOfLine?_of_some {p r : s.Pos} (h : endOfLineAt? p = some r) : endOfLine? p.rest = some r.rest := by
  have := endOfLineAt?_rest p
  rw [h] at this
  exact this.symm

theorem endOfLine?_of_none {p : s.Pos} (h : endOfLineAt? p = none) : endOfLine? p.rest = none := by
  have := endOfLineAt?_rest p
  rw [h] at this
  exact this.symm

/-! ### What the reader and the model compute -/

theorem infNanAt_rest (p : s.Pos) : infNanAt p = Model.infNan p.rest := by
  unfold infNanAt Model.infNan
  rw [← signAt_snd]
  generalize (signAt p).2 = q
  cases h₁ : matchAt? q ['i', 'n', 'f'] with
  | some r => rw [matchAt?_some.mp h₁]; rfl
  | none =>
    cases h₂ : matchAt? q ['n', 'a', 'n'] with
    | some r => rw [matchAt?_some.mp h₂]; rfl
    | none =>
      simp only [Option.isSome_none, Bool.or_false]
      split
      · rename_i r e; exact absurd e (matchAt?_none.mp h₁ r)
      · rename_i r e; exact absurd e (matchAt?_none.mp h₂ r)
      · rfl

theorem nameAt_rest (ps : List (String × s.Pos)) (why : Why) (p : s.Pos) :
    (nameAt ps why p).rest = Model.nameAt (names ps) why p.rest := by
  unfold nameAt Model.nameAt names
  rw [List.length_map, ← List.map_drop, List.head?_map, Option.map_map]
  cases (ps.drop (ps.length - why.rest)).head? <;> rfl

/-! ### Keys and values -/

theorem keyLoop_rest (n : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List (String × s.Pos)) {l₀ l : List Char}
    (h₀ : p₀.rest = l₀) (h : p.rest = l) (hl : l.length ≤ l₀.length) :
    ((keyLoop n p₀ p hp acc).mapError Fail.toModel).map (fun x => (names x.1, x.2.1.rest)) =
      (Model.keyLoop n l₀ l hl (names acc)).map (fun x => (x.1, x.2.1)) := by
  subst h₀ h
  rw [keyLoop, Model.keyLoop]
  split
  next hk =>
    split
    next => rfl
    next k r hk' => rw [simpleKey?_of_none hk] at hk'; cases hk'
  next k r hk =>
    symm
    split
    next hk' => rw [simpleKey?_of_some hk] at hk'; cases hk'
    next k' r' hk' =>
      rw [simpleKey?_of_some hk] at hk'
      cases hk'
      symm
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; rfl
      · simp only [hn, ↓reduceIte]
        split
        next c t hw =>
          have e : ws r.rest = c :: t.rest := wsAt_rest r ▸ next?_some.mp hw
          by_cases hc : c = '.'
          · subst hc
            simp only [↓reduceIte]
            split
            next t' hw' =>
              rw [e] at hw'
              cases hw'
              have hlt : p < wsAt t := Std.lt_of_lt_of_le (Std.lt_trans (Std.lt_of_lt_of_le (lt_of_simpleKeyAt? hk)
                (le_wsAt r)) (lt_of_next? hw)) (le_wsAt t)
              exact keyLoop_rest (n - 1) ((k, p) :: acc) rfl (wsAt_rest t) _
            next hw' => exact absurd e (hw' _)
          · simp only [hc, ↓reduceIte]
            split
            next t' hw' => rw [e] at hw'; exact absurd (List.cons.inj hw').1 hc
            next => simp [names, Except.map, Except.mapError, List.map_reverse]
        next hw =>
          have e : ws r.rest = [] := wsAt_rest r ▸ next?_none.mp hw
          split
          next t' hw' => rw [e] at hw'; cases hw'
          next => simp [names, Except.map, Except.mapError, List.map_reverse]
termination_by p
decreasing_by all_goals assumption

/-- The model reads a scalar where no array or inline table starts. -/
theorem Model.val_scalar {d : Nat} {l₀ l : List Char} {hl : l.length ≤ l₀.length}
    (h₁ : ∀ t, l ≠ '[' :: t) (h₂ : ∀ t, l ≠ '{' :: t) :
    (Model.val d l₀ l hl).map (fun x => (x.1, x.2.1)) =
      match scalar? l with
      | some x => .ok x
      | none => .error ⟨l, if Model.infNan l then .infNan else .value⟩ := by
  rw [Model.val.eq_3 _ _ _ _ (fun t _ e _ => h₁ t e) (fun t _ e _ => h₂ t e)]
  split <;> rename_i hv <;> simp [hv, Except.map]

/-- The reader reads a scalar as the model does. -/
theorem scalarVal_rest {p₀ p : s.Pos} {hp : p₀ ≤ p} :
    ((scalarVal p₀ p hp).mapError Fail.toModel).map (fun x => (x.1, x.2.1.rest)) =
      match scalar? p.rest with
      | some x => .ok x
      | none => .error ⟨p.rest, if Model.infNan p.rest then .infNan else .value⟩ := by
  rw [scalarVal]
  split
  next v r hv => rw [scalar?_of_some hv]; rfl
  next hv => rw [scalar?_of_none hv, ← infNanAt_rest]; rfl

mutual

theorem val_rest (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char} (h₀ : p₀.rest = l₀) (h : p.rest = l)
    (hl : l.length ≤ l₀.length) :
    ((val d p₀ p hp).mapError Fail.toModel).map (fun x => (x.1, x.2.1.rest)) =
      (Model.val d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  rw [val]
  split
  next c t hn =>
    have e : l = c :: t.rest := h ▸ next?_some.mp hn
    subst e
    have hlt : (wscnAt t).rest.length < p.rest.length :=
      rest_length_lt (Std.lt_of_lt_of_le (lt_of_next? hn) (le_wscnAt t))
    have hw : (wscn t.rest).length ≤ l₀.length := by
      have := wscn_length t.rest
      simp only [List.length_cons] at hl
      omega
    by_cases hc : c = '['
    · subst hc
      simp only [↓reduceIte]
      rw [Model.val.eq_1]
      by_cases hd : d = 0
      · simp only [hd, ↓reduceIte, Except.map, Except.mapError, Fail.toModel, h]
      · simp only [hd, ↓reduceIte]
        split
        next xs r hv =>
          obtain ⟨⟨xs', r'⟩, hv', e'⟩ := sim_ok (values_rest (d - 1) [] h₀ (wscnAt_rest t) hw) hv
          rw [hv']
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, e'⟩ := e'
          simp [Except.map, Except.mapError, e']
        next e hv =>
          rw [sim_error (values_rest (d - 1) [] h₀ (wscnAt_rest t) hw) hv]
          rfl
    · simp only [hc, ↓reduceIte]
      by_cases hc' : c = '{'
      · subst hc'
        simp only [↓reduceIte]
        rw [Model.val.eq_2]
        by_cases hd : d = 0
        · simp only [hd, ↓reduceIte, Except.map, Except.mapError, Fail.toModel, h]
        · simp only [hd, ↓reduceIte]
          split
          next ms ix r hv =>
            obtain ⟨⟨⟨ms', ix'⟩, r'⟩, hv', e'⟩ := sim_ok (keyVals_rest d #[] ∅ h₀ (wscnAt_rest t) hw) hv
            rw [hv']
            simp only [Prod.mk.injEq] at e'
            obtain ⟨⟨rfl, rfl⟩, e'⟩ := e'
            simp [Except.map, Except.mapError, e']
          next e hv =>
            rw [sim_error (keyVals_rest d #[] ∅ h₀ (wscnAt_rest t) hw) hv]
            rfl
      · simp only [hc', ↓reduceIte]
        rw [scalarVal_rest, Model.val_scalar (fun t e => hc (List.cons.inj e).1)
          (fun t e => hc' (List.cons.inj e).1), h]
  next hn =>
    have e : l = [] := h ▸ next?_none.mp hn
    subst e
    rw [scalarVal_rest, Model.val_scalar (l := []) (fun t e => nomatch e) (fun t e => nomatch e), h]
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

theorem values_rest (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List Value) {l₀ l : List Char}
    (h₀ : p₀.rest = l₀) (h : p.rest = l) (hl : l.length ≤ l₀.length) :
    ((values d p₀ p hp acc).mapError Fail.toModel).map (fun x => (x.1, x.2.1.rest)) =
      (Model.values d l₀ l hl acc).map (fun x => (x.1, x.2.1)) := by
  rw [values]
  split
  next r hm =>
    have e : l = ']' :: r.rest := by rw [← h, matchAt?_some.mp hm]; rfl
    subst e
    rw [Model.values.eq_1]
    rfl
  next hm =>
    rw [Model.values.eq_2 _ _ _ _ _ (fun r _ e _ => matchAt?_none.mp hm r (h.trans e))]
    have hlt₀ : p.rest.length ≤ p.rest.length := Nat.le_refl _
    split
    next e hv =>
      rw [sim_error (val_rest d h h (Nat.le_refl _)) hv]
      rfl
    next x t ht hv =>
      obtain ⟨⟨x', ⟨t', ht'⟩⟩, hv', e'⟩ := sim_ok (val_rest d h h (Nat.le_refl _)) hv
      rw [hv']
      dsimp only
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      split
      next c u hw =>
        have e2 : wscn t.rest = c :: u.rest := wscnAt_rest t ▸ next?_some.mp hw
        by_cases h₁ : c = ']'
        · subst h₁
          simp only [↓reduceIte]
          split
          next r hw' => rw [e2] at hw'; cases hw'; rfl
          next u' hw' => rw [e2] at hw'; simp at hw'
          next hw₁ hw₂ => exact absurd e2 (hw₁ _)
        · by_cases h₂ : c = ','
          · rw [ite_eq_right h₁, ite_eq_left h₂]
            subst h₂
            split
            next r hw' => rw [e2] at hw'; simp at hw'
            next u' hw' =>
              rw [e2] at hw'
              cases hw'
              have hlt : (wscnAt u).rest.length < p.rest.length :=
                rest_length_lt (Std.lt_of_le_of_lt ht (Std.lt_of_le_of_lt (le_wscnAt t)
                  (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wscnAt u))))
              exact values_rest d _ h₀ (wscnAt_rest u) _
            next hw₁ hw₂ => exact absurd e2 (hw₂ _)
          · rw [ite_eq_right h₁, ite_eq_right h₂]
            split
            next r hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₁
            next u' hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₂
            next => simp [Except.map, Except.mapError, Fail.toModel, wscnAt_rest]
      next hw =>
        have e2 : wscn t.rest = [] := wscnAt_rest t ▸ next?_none.mp hw
        split
        next r hw' => rw [e2] at hw'; cases hw'
        next u' hw' => rw [e2] at hw'; cases hw'
        next => simp [Except.map, Except.mapError, Fail.toModel, wscnAt_rest]
termination_by (p.rest.length, 1)
decreasing_by
  all_goals first | exact lex_right (Nat.le_refl _) (by decide) | exact lex_left (by assumption)

theorem keyVals_rest (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (ms : Array (String × Tree)) (ix : Index)
    {l₀ l : List Char} (h₀ : p₀.rest = l₀) (h : p.rest = l) (hl : l.length ≤ l₀.length) :
    ((keyVals d p₀ p hp ms ix).mapError Fail.toModel).map (fun x => (x.1, x.2.1.rest)) =
      (Model.keyVals d l₀ l hl ms ix).map (fun x => (x.1, x.2.1)) := by
  rw [keyVals]
  split
  next r hm =>
    have e : l = '}' :: r.rest := by rw [← h, matchAt?_some.mp hm]; rfl
    subst e
    rw [Model.keyVals.eq_1]
    rfl
  next hm =>
    rw [Model.keyVals.eq_2 _ _ _ _ _ _ (fun r _ e _ => matchAt?_none.mp hm r (h.trans e))]
    split
    next e hv =>
      rw [sim_error (keyVal_rest d h) hv]
      rfl
    next ps v t ht hv =>
      obtain ⟨⟨⟨ps', v'⟩, ⟨t', ht'⟩⟩, hv', e'⟩ := sim_ok (keyVal_rest d h) hv
      rw [hv']
      dsimp only
      simp only [Prod.mk.injEq] at e'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e'
      rw [names_fst]
      split
      next why hb =>
        rw [hb]
        simp [Except.map, Except.mapError, Fail.toModel, nameAt_rest, h]
      next ms' ix' hb =>
        rw [hb]
        dsimp only
        split
        next c u hw =>
          have e2 : wscn t.rest = c :: u.rest := wscnAt_rest t ▸ next?_some.mp hw
          by_cases h₁ : c = '}'
          · subst h₁
            simp only [↓reduceIte]
            split
            next r hw' => rw [e2] at hw'; cases hw'; rfl
            next u' hw' => rw [e2] at hw'; simp at hw'
            next hw₁ hw₂ => exact absurd e2 (hw₁ _)
          · by_cases h₂ : c = ','
            · rw [ite_eq_right h₁, ite_eq_left h₂]
              subst h₂
              split
              next r hw' => rw [e2] at hw'; simp at hw'
              next u' hw' =>
                rw [e2] at hw'
                cases hw'
                have hlt : (wscnAt u).rest.length < p.rest.length :=
                  rest_length_lt (Std.lt_trans ht (Std.lt_of_le_of_lt (le_wscnAt t)
                    (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wscnAt u))))
                exact keyVals_rest d ms' ix' h₀ (wscnAt_rest u) _
              next hw₁ hw₂ => exact absurd e2 (hw₂ _)
            · rw [ite_eq_right h₁, ite_eq_right h₂]
              split
              next r hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₁
              next u' hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₂
              next => simp [Except.map, Except.mapError, Fail.toModel, wscnAt_rest]
        next hw =>
          have e2 : wscn t.rest = [] := wscnAt_rest t ▸ next?_none.mp hw
          split
          next r hw' => rw [e2] at hw'; cases hw'
          next u' hw' => rw [e2] at hw'; cases hw'
          next => simp [Except.map, Except.mapError, Fail.toModel, wscnAt_rest]
termination_by (p.rest.length, 1)
decreasing_by
  all_goals first | exact lex_right (Nat.le_refl _) (by decide) | exact lex_left (by assumption)

theorem keyVal_rest (d : Nat) {p : s.Pos} {l : List Char} (h : p.rest = l) :
    ((keyVal d p).mapError Fail.toModel).map (fun x => ((names x.1.1, x.1.2), x.2.1.rest)) =
      (Model.keyVal d l).map (fun x => (x.1, x.2.1)) := by
  rw [keyVal, Model.keyVal]
  have ih := keyLoop_rest d [] h h (Nat.le_refl _) (hp := Std.le_refl p)
  rw [show names ([] : List (String × s.Pos)) = [] from rfl] at ih
  split
  next e hk =>
    rw [sim_error ih hk]
    rfl
  next ps t ht hk =>
    obtain ⟨⟨ps', ⟨t', ht'⟩⟩, hk', e'⟩ := sim_ok ih hk
    rw [hk']
    dsimp only
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    split
    next c u hw =>
      have e2 : ws t.rest = c :: u.rest := wsAt_rest t ▸ next?_some.mp hw
      by_cases hc : c = '='
      · subst hc
        simp only [↓reduceIte]
        symm
        split
        next u' hw' =>
          rw [e2] at hw'
          cases hw'
          symm
          rw [names_length]
          have hlt : (wsAt u).rest.length < p.rest.length :=
            rest_length_lt (Std.lt_of_le_of_lt (Std.le_trans ht (le_wsAt t))
              (Std.lt_of_lt_of_le (lt_of_next? hw) (le_wsAt u)))
          split
          next v r hr hv =>
            obtain ⟨⟨v', ⟨r', hr'⟩⟩, hv', e3⟩ := sim_ok (val_rest (d - ps.length) (wsAt_rest u) (wsAt_rest u)
              (Nat.le_refl _)) hv
            rw [hv']
            dsimp only
            simp only [Prod.mk.injEq] at e3
            obtain ⟨rfl, rfl⟩ := e3
            rfl
          next e hv =>
            rw [sim_error (val_rest (d - ps.length) (wsAt_rest u) (wsAt_rest u) (Nat.le_refl _)) hv]
            rfl
        next hw' => exact absurd e2 (hw' _)
      · simp only [hc, ↓reduceIte]
        split
        next u' hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 hc
        next => simp [Except.map, Except.mapError, Fail.toModel, wsAt_rest]
    next hw =>
      have e2 : ws t.rest = [] := wsAt_rest t ▸ next?_none.mp hw
      split
      next u' hw' => rw [e2] at hw'; cases hw'
      next => simp [Except.map, Except.mapError, Fail.toModel, wsAt_rest]
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

end

/-! ### Expressions -/

theorem exprs_rest (d : Nat) {p : s.Pos} (root : Array (String × Tree)) (index : Index) (current : List String)
    (headers : Nat) {l : List Char} (h : p.rest = l) :
    (exprs d p root index current headers).mapError Fail.toModel = Model.exprs d l root index current headers := by
  rw [exprs]
  split
  next hp =>
    subst hp
    rw [rest_endPos] at h
    subst h
    rw [Model.exprs.eq_1]
    rfl
  next hp =>
    obtain ⟨c, s', rfl⟩ : ∃ c s', l = c :: s' := ⟨_, _, h.symm.trans (rest_next p hp)⟩
    rw [Model.exprs.eq_2]
    have ew : (wsAt p).rest = ws (c :: s') := by rw [wsAt_rest, h]
    split
    next t hm =>
      have e1 : ws (c :: s') = '[' :: '[' :: t.rest := by rw [← ew, matchAt?_some.mp hm]; rfl
      symm
      split
      next t' hw =>
        rw [e1] at hw
        cases hw
        symm
        have ih := keyLoop_rest (d - 1) [] (wsAt_rest t) (wsAt_rest t) (Nat.le_refl _) (hp := Std.le_refl _)
        rw [show names ([] : List (String × s.Pos)) = [] from rfl] at ih
        split
        next e hk => rw [sim_error ih hk]; rfl
        next ps u hu hk =>
          obtain ⟨⟨ps', ⟨u', hu'⟩⟩, hk', e'⟩ := sim_ok ih hk
          rw [hk']
          dsimp only
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          split
          next w hm₂ =>
            have e2 : ws u.rest = ']' :: ']' :: w.rest := by rw [← wsAt_rest, matchAt?_some.mp hm₂]; rfl
            symm
            split
            next w' hw =>
              rw [e2] at hw
              cases hw
              symm
              split
              next hl =>
                have e3 := endOfLine?_of_none hl
                symm
                split
                next => simp [Except.mapError, Fail.toModel, commentAt?_getD, wsAt_rest]
                next r hl' => rw [e3] at hl'; cases hl'
              next r hl =>
                have e3 := endOfLine?_of_some hl
                symm
                split
                next hl' => rw [e3] at hl'; cases hl'
                next r' hl' =>
                  rw [e3] at hl'
                  cases hl'
                  symm
                  rw [names_fst]
                  split
                  next why hb =>
                    rw [hb]
                    simp [Except.mapError, Fail.toModel, nameAt_rest, wsAt_rest]
                  next root' index' hb =>
                    rw [hb]
                    dsimp only
                    split
                    next hd =>
                      have hlt : p < r := by
                        have := le_iff_length.mp (le_wsAt p)
                        have := lt_iff_length.mp (lt_of_matchAt? hm (by simp))
                        have := le_iff_length.mp (le_wsAt t)
                        have := le_iff_length.mp hu
                        have := le_iff_length.mp (le_wsAt u)
                        have := lt_iff_length.mp (lt_of_matchAt? hm₂ (by simp))
                        have := le_iff_length.mp (le_of_endOfLineAt? hl)
                        rw [lt_iff_length]
                        omega
                      exact exprs_rest d root' index' _ (headers + 1) rfl
                    next hd =>
                      simp [Except.mapError, Fail.toModel, wsAt_rest]
            next hw => exact absurd e2 (hw _)
          next hm₂ =>
            split
            next w' hw => exact absurd ((wsAt_rest u).trans hw) (matchAt?_none.mp hm₂ w')
            next => simp [Except.mapError, Fail.toModel, wsAt_rest]
      next t' hn hw => rw [e1] at hw; cases hw; exact (hn _ rfl).elim
      next hn₁ hn₂ => exact absurd e1 (hn₁ _)
    next hm =>
      split
      next t hm' =>
        have e1 : ws (c :: s') = '[' :: t.rest := by rw [← ew, matchAt?_some.mp hm']; rfl
        symm
        split
        next t' hw => exact absurd (ew.trans hw) (matchAt?_none.mp hm t')
        next t' hn hw =>
          rw [e1] at hw
          cases hw
          symm
          have ih := keyLoop_rest (d - 1) [] (wsAt_rest t) (wsAt_rest t) (Nat.le_refl _) (hp := Std.le_refl _)
          rw [show names ([] : List (String × s.Pos)) = [] from rfl] at ih
          split
          next e hk => rw [sim_error ih hk]; rfl
          next ps u hu hk =>
            obtain ⟨⟨ps', ⟨u', hu'⟩⟩, hk', e'⟩ := sim_ok ih hk
            rw [hk']
            dsimp only
            simp only [Prod.mk.injEq] at e'
            obtain ⟨rfl, rfl⟩ := e'
            split
            next w hm₂ =>
              have e2 : ws u.rest = ']' :: w.rest := by rw [← wsAt_rest, matchAt?_some.mp hm₂]; rfl
              symm
              split
              next w' hw =>
                rw [e2] at hw
                cases hw
                symm
                split
                next hl =>
                  have e3 := endOfLine?_of_none hl
                  symm
                  split
                  next => simp [Except.mapError, Fail.toModel, commentAt?_getD, wsAt_rest]
                  next r hl' => rw [e3] at hl'; cases hl'
                next r hl =>
                  have e3 := endOfLine?_of_some hl
                  symm
                  split
                  next hl' => rw [e3] at hl'; cases hl'
                  next r' hl' =>
                    rw [e3] at hl'
                    cases hl'
                    symm
                    rw [names_fst]
                    split
                    next why hb =>
                      rw [hb]
                      simp [Except.mapError, Fail.toModel, nameAt_rest, wsAt_rest]
                    next root' index' hb =>
                      rw [hb]
                      dsimp only
                      split
                      next hd =>
                        have hlt : p < r := by
                          have := le_iff_length.mp (le_wsAt p)
                          have := lt_iff_length.mp (lt_of_matchAt? hm' (by simp))
                          have := le_iff_length.mp (le_wsAt t)
                          have := le_iff_length.mp hu
                          have := le_iff_length.mp (le_wsAt u)
                          have := lt_iff_length.mp (lt_of_matchAt? hm₂ (by simp))
                          have := le_iff_length.mp (le_of_endOfLineAt? hl)
                          rw [lt_iff_length]
                          omega
                        exact exprs_rest d root' index' _ (headers + 1) rfl
                      next hd =>
                        simp [Except.mapError, Fail.toModel, wsAt_rest]
              next hw => exact absurd e2 (hw _)
            next hm₂ =>
              split
              next w' hw => exact absurd ((wsAt_rest u).trans hw) (matchAt?_none.mp hm₂ w')
              next => simp [Except.mapError, Fail.toModel, wsAt_rest]
        next hn₁ hn₂ => exact absurd e1 (hn₂ _)
      next hm' =>
        symm
        split
        next t' hw => exact absurd (ew.trans hw) (matchAt?_none.mp hm t')
        next t' hn hw => exact absurd (ew.trans hw) (matchAt?_none.mp hm' t')
        next hn₁ hn₂ =>
          symm
          split
          next r hl =>
            have e3 : endOfLine? (c :: s') = some r.rest := h ▸ endOfLine?_of_some hl
            symm
            split
            next r' hl' =>
              rw [e3] at hl'
              cases hl'
              symm
              have hlt : p < r := lt_of_endOfLineAt? hl hp
              exact exprs_rest d root index current headers rfl
            next hl' => rw [e3] at hl'; cases hl'
          next hl =>
            have e3 : endOfLine? (c :: s') = none := h ▸ endOfLine?_of_none hl
            symm
            split
            next r' hl' => rw [e3] at hl'; cases hl'
            next hl' =>
              symm
              have ih := keyVal_rest (d - tpathDepth current root index) ew
              split
              next e hk => rw [sim_error ih hk]; rfl
              next ps v t ht hk =>
                obtain ⟨⟨⟨ps', v'⟩, ⟨t', ht'⟩⟩, hk', e'⟩ := sim_ok ih hk
                rw [hk']
                dsimp only
                simp only [Prod.mk.injEq] at e'
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e'
                split
                next hl₂ =>
                  have e4 := endOfLine?_of_none hl₂
                  symm
                  split
                  next => simp [Except.mapError, Fail.toModel, commentAt?_getD, wsAt_rest]
                  next r hl' => rw [e4] at hl'; cases hl'
                next r hl₂ =>
                  have e4 := endOfLine?_of_some hl₂
                  symm
                  split
                  next hl' => rw [e4] at hl'; cases hl'
                  next r' hl' =>
                    rw [e4] at hl'
                    cases hl'
                    symm
                    rw [names_fst]
                    split
                    next why hb =>
                      rw [hb]
                      simp [Except.mapError, Fail.toModel, nameAt_rest, ew]
                    next root' index' hb =>
                      rw [hb]
                      dsimp only
                      have hlt : p < r :=
                        Std.lt_of_lt_of_le (Std.lt_of_le_of_lt (le_wsAt p) ht) (le_of_endOfLineAt? hl₂)
                      exact exprs_rest d root' index' current headers rfl
termination_by p
decreasing_by all_goals assumption

/-- What the reader reads of a text is what the model reads of its characters, and where the reader refuses it, the
model refuses it at the rest of the text from there, for the same reason. -/
theorem text_rest (d : Nat) (s : Slice) : (text d s).mapError Fail.toModel = Model.text d s.startPos.rest := by
  rw [text, Model.text]
  have ih := exprs_rest d (p := s.startPos) #[] ∅ [] 0 rfl
  split
  next e he => rw [← ih, he]; rfl
  next root index he =>
    rw [← ih, he]
    by_cases hd : depthF (Tree.toValue (.table .header root index)) ≤ d
    · simp [hd, Except.mapError]
    · simp [hd, Except.mapError, Fail.toModel, rest_endPos]

end ExactJSON.TOML
