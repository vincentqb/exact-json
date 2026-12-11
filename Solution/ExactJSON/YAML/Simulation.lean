module

public import Solution.ExactJSON.YAML.Model

/-!
The reader of `ExactYAML.Read` computes, at each position, what the model of `ExactYAML.Model` computes on the rest of
the text from there: the same values, stopping where the model stops, so that it reads a text as the model reads its
characters (`text_eq`). Each function of the reader is matched with the model's function by a lemma that maps positions
to their rests: a lexical function by the lemmas of `ExactYAML.Lex`, which match it with the function of
`ExactYAML.Grammar`, and a function of the parser by the lemmas below, which follow the two functions together, case by
case, through the same recursion.
-/

@[expose] public section

namespace ExactJSON.YAML

open String

variable {s : Slice}

/-! ### Options that match -/

/-- Where the reader reads, the model reads what it matches. -/
theorem sim_some {α β γ : Type} {x : Option α} {y : Option β} {f : α → γ} {g : β → γ}
    (e : x.map f = y.map g) {a : α} (hx : x = some a) : ∃ b, y = some b ∧ g b = f a := by
  subst hx
  cases y with
  | none => simp at e
  | some b => exact ⟨b, rfl, by simpa using e.symm⟩

/-- Where the reader refuses, the model refuses. -/
theorem sim_none {α β γ : Type} {x : Option α} {y : Option β} {f : α → γ} {g : β → γ}
    (e : x.map f = y.map g) (hx : x = none) : y = none := by
  subst hx
  cases y with
  | none => rfl
  | some b => simp at e

theorem sim_map {α β γ δ α' β' : Type} {x : Option α} {y : Option β} {f : α → γ} {g : β → γ}
    (e : x.map f = y.map g) {F : α → α'} {G : β → β'} {f' : α' → δ} {g' : β' → δ} (k : γ → δ)
    (hF : ∀ a, f' (F a) = k (f a)) (hG : ∀ b, g' (G b) = k (g b)) : (x.map F).map f' = (y.map G).map g' := by
  cases x <;> cases y <;> simp_all

theorem sim_bind {α β γ δ α' β' : Type} {x : Option α} {y : Option β} {f : α → γ} {g : β → γ}
    (e : x.map f = y.map g) {F : α → Option α'} {G : β → Option β'} {f' : α' → δ} {g' : β' → δ}
    (k : γ → Option δ) (hF : ∀ a, (F a).map f' = k (f a)) (hG : ∀ b, (G b).map g' = k (g b)) :
    (x.bind F).map f' = (y.bind G).map g' := by
  cases x <;> cases y <;> simp_all

theorem map_orElse {α β γ : Type} {x x' : Option α} {y y' : Option β} {f : α → γ} {g : β → γ}
    (h₁ : x.map f = y.map g) (h₂ : x'.map f = y'.map g) :
    (x.orElse fun _ => x').map f = (y.orElse fun _ => y').map g := by
  cases x <;> cases y <;> simp_all [Option.orElse]

/-! ### Scalars and keys -/

theorem scalarAt_rest (inFlow : Bool) {p₀ p : s.Pos} {hp : p₀ ≤ p} :
    (scalarAt inFlow p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      ((quoted? p.rest).map (fun x => (Value.string (String.ofList x.1), x.2))).orElse fun _ =>
        (plain? inFlow p.rest).bind fun x => (resolve x.1).map fun v => (v, x.2) := by
  unfold scalarAt
  split
  next t r hq =>
    rw [quotedAt?_some hq]
    simp [String.ofList_toList]
  next hq =>
    rw [quotedAt?_none hq]
    split
    next t r hp' =>
      rw [plainAt?_some hp']
      simp only [Option.map_none, Option.orElse, Option.bind_some, Option.map_map, ← resolveS_eq]
      cases resolveS t <;> rfl
    next hp' =>
      rw [plainAt?_none hp']
      rfl

theorem Model.flowNode_scalar (n : Int) (inFlow : Bool) (d : Nat) {l₀ l : List Char} (hl : l.length ≤ l₀.length)
    (h₁ : ∀ t, l ≠ '[' :: t) (h₂ : ∀ t, l ≠ '{' :: t) :
    (Model.flowNode n inFlow d l₀ l hl).map (fun x => (x.1, x.2.1)) =
      ((quoted? l).map (fun x => (Value.string (String.ofList x.1), x.2))).orElse fun _ =>
        (plain? inFlow l).bind fun x => (resolve x.1).map fun v => (v, x.2) := by
  rw [Model.flowNode.eq_3 _ _ _ _ _ _ (fun t _ e _ => h₁ t e) (fun t _ e _ => h₂ t e)]
  split
  next t r hq =>
    simp only [hq, Option.map_some, Option.orElse]
  next hq =>
    simp only [hq, Option.map_none, Option.orElse]
    split
    next t r hp =>
      simp only [hp, Option.bind_some, Option.map_map]
      cases resolve t <;> rfl
    next hp =>
      simp only [hp, Option.bind_none, Option.map_none]

theorem colonAt?_rest {p r : s.Pos} (hpr : p ≤ r) : (colonAt? p r).map (·.rest) = Model.colon? p.rest r.rest := by
  have hpq := Std.le_trans hpr (le_dropWhileAt white r)
  have hw := withinAt_iff hpq 1024
  unfold colonAt? Model.colon?
  rw [← dropWhileAt_rest]
  cases hn : next? (dropWhileAt white r) with
  | none => rw [next?_none.mp hn]; rfl
  | some x =>
    obtain ⟨c, u⟩ := x
    rw [next?_some.mp hn] at hw ⊢
    dsimp only
    by_cases hc : c = ':'
    · subst hc
      rw [ite_eq_left rfl]
      by_cases hk : p.rest.length - (':' :: u.rest).length ≤ 1024
      · rw [ite_eq_left (hw.mpr hk)]
        exact (ite_eq_left hk).symm
      · rw [ite_eq_right (fun e' => hk (hw.mp e'))]
        exact (ite_eq_right hk).symm
    · rw [ite_eq_right hc]
      split
      next u' e' => exact absurd (List.cons.inj e').1 hc
      next => rfl

theorem colonAt?_key {p r : s.Pos} (hpr : p ≤ r) (key : String) :
    ((colonAt? p r).map (key, ·)).map (fun x => (x.1, x.2.rest)) = (Model.colon? p.rest r.rest).map (key, ·) := by
  rw [← colonAt?_rest hpr, Option.map_map, Option.map_map]
  rfl

theorem mapKeyAt?_rest (p : s.Pos) : (mapKeyAt? p).map (fun x => (x.1, x.2.rest)) = Model.mapKey? p.rest := by
  unfold mapKeyAt? Model.mapKey? blockKey?
  split
  next t r hq =>
    rw [quotedAt?_some hq]
    dsimp only
    rw [String.ofList_toList]
    exact colonAt?_key (Std.le_of_lt (lt_of_quotedAt? hq)) t
  next hq =>
    rw [quotedAt?_none hq]
    split
    next r hr =>
      rw [plainSpanAt?_some hr]
      dsimp only
      rw [← resolveS_eq]
      have hc := colonAt?_rest (Std.le_of_lt (lt_of_plainSpanAt? hr))
      cases resolveS (textBetween p r) with
      | none => cases colonAt? p r <;> rfl
      | some v =>
        cases v with
        | string k =>
          dsimp only
          rw [← hc]
          cases colonAt? p r <;> rfl
        | _ => cases colonAt? p r <;> rfl
    next hr =>
      rw [plainSpanAt?_none hr]
      rfl

/-! ### Flow collections -/

mutual

theorem flowNode_rest (n : Int) (inFlow : Bool) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (flowNode n inFlow d p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      (Model.flowNode n inFlow d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  rw [flowNode]
  split
  next c t hn =>
    have e : l = c :: t.rest := h ▸ next?_some.mp hn
    subst e
    have hlt : (sepAt n t).rest.length < p.rest.length :=
      rest_length_lt (Std.lt_of_lt_of_le (lt_of_next? hn) (le_sepAt n t))
    dsimp only
    by_cases h₁ : c = '['
    · subst h₁
      rw [ite_eq_left rfl, Model.flowNode.eq_1]
      by_cases hd : d = 0
      · rw [ite_eq_left hd, ite_eq_left hd]
        rfl
      · rw [ite_eq_right hd, ite_eq_right hd]
        split
        next r hm =>
          have e2 : sep n t.rest = ']' :: r.rest := by rw [← sepAt_rest]; exact matchAt?_some.mp hm
          split
          next r' hr' => rw [e2] at hr'; cases hr'; rfl
          next hr' => exact absurd e2 (hr' _)
        next hm =>
          split
          next r' hr' => exact (matchAt?_none.mp hm r' (by rw [sepAt_rest, hr']; rfl)).elim
          next hr' =>
            dsimp only
            exact sim_map (flowEntries_rest n (d - 1) [] (sepAt_rest n t)) (fun y => (.array y.1.toArray, y.2))
              (fun _ => rfl) (fun _ => rfl)
    · rw [ite_eq_right h₁]
      by_cases h₂ : c = '{'
      · subst h₂
        rw [ite_eq_left rfl, Model.flowNode.eq_2]
        by_cases hd : d = 0
        · rw [ite_eq_left hd, ite_eq_left hd]
          rfl
        · rw [ite_eq_right hd, ite_eq_right hd]
          split
          next r hm =>
            have e2 : sep n t.rest = '}' :: r.rest := by rw [← sepAt_rest]; exact matchAt?_some.mp hm
            split
            next r' hr' => rw [e2] at hr'; cases hr'; rfl
            next hr' => exact absurd e2 (hr' _)
          next hm =>
            split
            next r' hr' => exact (matchAt?_none.mp hm r' (by rw [sepAt_rest, hr']; rfl)).elim
            next hr' =>
              dsimp only
              exact sim_bind (flowPairs_rest n (d - 1) [] (sepAt_rest n t))
                (fun y => (table? y.1).map fun v => (v, y.2))
                (fun a => by cases table? a.1 <;> rfl) (fun b => by cases table? b.1 <;> rfl)
      · have h₁' : ∀ t' : List Char, c :: t.rest ≠ '[' :: t' := fun _ e => h₁ (List.cons.inj e).1
        have h₂' : ∀ t' : List Char, c :: t.rest ≠ '{' :: t' := fun _ e => h₂ (List.cons.inj e).1
        rw [ite_eq_right h₂, scalarAt_rest, Model.flowNode_scalar _ _ _ _ h₁' h₂', next?_some.mp hn]
  next hn =>
    have e : l = [] := h ▸ next?_none.mp hn
    subst e
    have h₁' : ∀ t' : List Char, ([] : List Char) ≠ '[' :: t' := fun _ e => nomatch e
    have h₂' : ∀ t' : List Char, ([] : List Char) ≠ '{' :: t' := fun _ e => nomatch e
    rw [scalarAt_rest, Model.flowNode_scalar _ _ _ _ h₁' h₂', next?_none.mp hn]
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

theorem flowEntries_rest (n : Int) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List Value) {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (flowEntries n d p₀ p hp acc).map (fun x => (x.1, x.2.1.rest)) =
      (Model.flowEntries n d l₀ l hl acc).map (fun x => (x.1, x.2.1)) := by
  rw [flowEntries, Model.flowEntries.eq_1]
  have ih := flowNode_rest n true d (p₀ := p) (p := p) (hp := Std.le_refl p) (l₀ := l) h (hl := Nat.le_refl _)
  split
  next hv =>
    rw [sim_none ih hv]
    rfl
  next x t ht hv =>
    obtain ⟨⟨x', ⟨t', ht'⟩⟩, hv', e'⟩ := sim_some ih hv
    rw [hv']
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    dsimp only
    split
    next c u hw =>
      have e2 : sep n t.rest = c :: u.rest := by rw [← sepAt_rest]; exact next?_some.mp hw
      by_cases h₁ : c = ']'
      · subst h₁
        rw [ite_eq_left rfl]
        split
        next r hr => rw [e2] at hr; cases hr; rfl
        next u' hr => rw [e2] at hr; simp at hr
        next hr₁ hr₂ => exact absurd e2 (hr₁ _)
      · rw [ite_eq_right h₁]
        by_cases h₂ : c = ','
        · subst h₂
          rw [ite_eq_left rfl]
          symm
          split
          next r hr => rw [e2] at hr; simp at hr
          next u' hr =>
            rw [e2] at hr
            cases hr
            symm
            split
            next r hm =>
              have e3 : sep n u.rest = ']' :: r.rest := by rw [← sepAt_rest]; exact matchAt?_some.mp hm
              split
              next r' hr' => rw [e3] at hr'; cases hr'; rfl
              next hr' => exact absurd e3 (hr' _)
            next hm =>
              split
              next r' hr' => exact (matchAt?_none.mp hm r' (by rw [sepAt_rest, hr']; rfl)).elim
              next hr' =>
                have hlt : (sepAt n u).rest.length < p.rest.length :=
                  rest_length_lt (Std.lt_of_lt_of_le (Std.lt_of_le_of_lt (Std.le_trans ht (le_sepAt n t))
                    (lt_of_next? hw)) (le_sepAt n u))
                exact flowEntries_rest n d (x' :: acc) (sepAt_rest n u)
          next hr₁ hr₂ => exact absurd e2 (hr₂ _)
        · rw [ite_eq_right h₂]
          split
          next r hr => rw [e2] at hr; exact absurd (List.cons.inj hr).1 h₁
          next u' hr => rw [e2] at hr; exact absurd (List.cons.inj hr).1 h₂
          next => rfl
    next hw =>
      have e2 : sep n t.rest = [] := by rw [← sepAt_rest]; exact next?_none.mp hw
      split
      next r hr => rw [e2] at hr; cases hr
      next u' hr => rw [e2] at hr; cases hr
      next => rfl
termination_by (p.rest.length, 1)
decreasing_by all_goals first | exact lex_right (Nat.le_refl _) (by decide) | exact lex_left (by assumption)

theorem flowPairs_rest (n : Int) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List (String × Value))
    {l₀ l : List Char} (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (flowPairs n d p₀ p hp acc).map (fun x => (x.1, x.2.1.rest)) =
      (Model.flowPairs n d l₀ l hl acc).map (fun x => (x.1, x.2.1)) := by
  rw [flowPairs, Model.flowPairs.eq_1]
  have ih := flowPair_rest n d (p₀ := p) (p := p) (hp := Std.le_refl p) (l₀ := l) h (hl := Nat.le_refl _)
  split
  next hv =>
    rw [sim_none ih hv]
    rfl
  next m t ht hv =>
    obtain ⟨⟨m', ⟨t', ht'⟩⟩, hv', e'⟩ := sim_some ih hv
    rw [hv']
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    dsimp only
    split
    next c u hw =>
      have e2 : sep n t.rest = c :: u.rest := by rw [← sepAt_rest]; exact next?_some.mp hw
      by_cases h₁ : c = '}'
      · subst h₁
        rw [ite_eq_left rfl]
        split
        next r hr => rw [e2] at hr; cases hr; rfl
        next u' hr => rw [e2] at hr; simp at hr
        next hr₁ hr₂ => exact absurd e2 (hr₁ _)
      · rw [ite_eq_right h₁]
        by_cases h₂ : c = ','
        · subst h₂
          rw [ite_eq_left rfl]
          symm
          split
          next r hr => rw [e2] at hr; simp at hr
          next u' hr =>
            rw [e2] at hr
            cases hr
            symm
            split
            next r hm =>
              have e3 : sep n u.rest = '}' :: r.rest := by rw [← sepAt_rest]; exact matchAt?_some.mp hm
              split
              next r' hr' => rw [e3] at hr'; cases hr'; rfl
              next hr' => exact absurd e3 (hr' _)
            next hm =>
              split
              next r' hr' => exact (matchAt?_none.mp hm r' (by rw [sepAt_rest, hr']; rfl)).elim
              next hr' =>
                have hlt : (sepAt n u).rest.length < p.rest.length :=
                  rest_length_lt (Std.lt_of_lt_of_le (Std.lt_of_le_of_lt (Std.le_trans ht (le_sepAt n t))
                    (lt_of_next? hw)) (le_sepAt n u))
                exact flowPairs_rest n d (m' :: acc) (sepAt_rest n u)
          next hr₁ hr₂ => exact absurd e2 (hr₂ _)
        · rw [ite_eq_right h₂]
          split
          next r hr => rw [e2] at hr; exact absurd (List.cons.inj hr).1 h₁
          next u' hr => rw [e2] at hr; exact absurd (List.cons.inj hr).1 h₂
          next => rfl
    next hw =>
      have e2 : sep n t.rest = [] := by rw [← sepAt_rest]; exact next?_none.mp hw
      split
      next r hr => rw [e2] at hr; cases hr
      next u' hr => rw [e2] at hr; cases hr
      next => rfl
termination_by (p.rest.length, 1)
decreasing_by all_goals first | exact lex_right (Nat.le_refl _) (by decide) | exact lex_left (by assumption)

theorem flowPair_rest (n : Int) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (flowPair n d p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      (Model.flowPair n d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  rw [flowPair, Model.flowPair.eq_1]
  refine map_orElse ?_ ?_
  · split
    next t u hq =>
      have e : quoted? l = some (t.toList, u.rest) := h ▸ quotedAt?_some hq
      symm
      split
      next t' u' hq' =>
        rw [e] at hq'
        cases hq'
        symm
        split
        next c w hc =>
          have e2 : sep n u.rest = c :: w.rest := by rw [← sepAt_rest]; exact next?_some.mp hc
          dsimp only
          by_cases h₁ : c = ':'
          · subst h₁
            rw [ite_eq_left rfl]
            split
            next w' hw' =>
              rw [e2] at hw'
              cases hw'
              have hlt : (sepAt n w).rest.length < p.rest.length :=
                rest_length_lt (Std.lt_of_lt_of_le (Std.lt_trans (lt_of_quotedAt? hq)
                  (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_next? hc))) (le_sepAt n w))
              exact sim_map (flowNode_rest n true d (sepAt_rest n w)) (fun y => ((t, y.1), y.2))
                (fun _ => rfl) (fun _ => by rw [String.ofList_toList])
            next hw' => exact absurd e2 (hw' _)
          · rw [ite_eq_right h₁]
            split
            next w' hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₁
            next => rfl
        next hc =>
          have e2 : sep n u.rest = [] := by rw [← sepAt_rest]; exact next?_none.mp hc
          split
          next w' hw' => rw [e2] at hw'; cases hw'
          next => rfl
      next hq' => rw [e] at hq'; cases hq'
    next hq =>
      have e : quoted? l = none := h ▸ quotedAt?_none hq
      split
      next t' u' hq' => rw [e] at hq'; cases hq'
      next => rfl
  · split
    next t u hq =>
      have e : plain? true l = some (t.toList, u.rest) := h ▸ plainAt?_some hq
      symm
      split
      next t' u' hq' =>
        rw [e] at hq'
        cases hq'
        symm
        rw [← resolveS_eq]
        cases resolveS t with
        | none => rfl
        | some v =>
          cases v with
          | string k =>
            dsimp only
            split
            next c w hc =>
              have e2 : sep n u.rest = c :: w.rest := by rw [← sepAt_rest]; exact next?_some.mp hc
              by_cases h₁ : c = ':'
              · subst h₁
                rw [ite_eq_left rfl]
                symm
                split
                next w' hw' =>
                  rw [e2] at hw'
                  cases hw'
                  symm
                  rw [anyAt_rest]
                  by_cases hs : w.rest.head?.any (plainSafe true) = true
                  · rw [ite_eq_left hs, ite_eq_left hs]
                    rfl
                  · rw [ite_eq_right hs, ite_eq_right hs]
                    split
                    next x hx =>
                      have e3 := separateAt?_some hx
                      split
                      next x' hx' =>
                        rw [e3] at hx'
                        cases hx'
                        have hlt : x.rest.length < p.rest.length :=
                          rest_length_lt (Std.lt_of_lt_of_le (Std.lt_trans (lt_of_plainAt? hq)
                            (Std.lt_of_le_of_lt (le_sepAt n u) (lt_of_next? hc))) (le_of_separateAt? hx))
                        exact sim_map (flowNode_rest n true d rfl) (fun y => ((k, y.1), y.2))
                          (fun _ => rfl) (fun _ => rfl)
                      next hx' => rw [e3] at hx'; cases hx'
                    next hx =>
                      have e3 := separateAt?_none hx
                      split
                      next x' hx' => rw [e3] at hx'; cases hx'
                      next => rfl
                next hw' => exact absurd e2 (hw' _)
              · rw [ite_eq_right h₁]
                split
                next w' hw' => rw [e2] at hw'; exact absurd (List.cons.inj hw').1 h₁
                next => rfl
            next hc =>
              have e2 : sep n u.rest = [] := by rw [← sepAt_rest]; exact next?_none.mp hc
              split
              next w' hw' => rw [e2] at hw'; cases hw'
              next => rfl
          | _ => rfl
      next hq' => rw [e] at hq'; cases hq'
    next hq =>
      have e : plain? true l = none := h ▸ plainAt?_none hq
      split
      next t' u' hq' => rw [e] at hq'; cases hq'
      next => rfl
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

end

/-! ### Block collections -/

mutual

theorem blockAfter_rest (n : Int) (out : Bool) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (blockAfter n out d p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      (Model.blockAfter n out d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  subst h
  rw [blockAfter, Model.blockAfter.eq_1]
  refine map_orElse ?_ ?_
  · by_cases hw : anyAt white p = true
    · have hw' : p.rest.head?.any white = true := by rw [← anyAt_rest]; exact hw
      rw [dite_eq_left hw, dite_eq_left hw']
      dsimp only
      refine map_orElse ?_ ?_
      · split
        next c t hd =>
          have e2 : p.rest.dropWhile white = c :: t.rest := by rw [← dropWhileAt_rest]; exact next?_some.mp hd
          by_cases h₁ : c = '|'
          · subst h₁
            rw [ite_eq_left rfl]
            symm
            split
            next t' hd' =>
              rw [e2] at hd'
              cases hd'
              symm
              split
              next text r hl' =>
                have e3 := literalAt?_some hl'
                split
                next text' r' hl'' => rw [e3] at hl''; cases hl''; rfl
                next hl'' => rw [e3] at hl''; cases hl''
              next hl' =>
                have e3 := literalAt?_none hl'
                split
                next text' r' hl'' => rw [e3] at hl''; cases hl''
                next => rfl
            next hd' => exact absurd e2 (hd' _)
          · rw [ite_eq_right h₁]
            split
            next t' hd' => rw [e2] at hd'; exact absurd (List.cons.inj hd').1 h₁
            next => rfl
        next hd =>
          have e2 : p.rest.dropWhile white = [] := by rw [← dropWhileAt_rest]; exact next?_none.mp hd
          split
          next t' hd' => rw [e2] at hd'; cases hd'
          next => rfl
      · have ih := flowNode_rest (n + 1) false d (p₀ := p₀) (p := dropWhileAt white p)
          (hp := Std.le_trans hp (le_dropWhileAt white p)) (l₀ := l₀) (dropWhileAt_rest white p)
          (hl := Nat.le_trans (dropWhile_length_le white p.rest) hl)
        split
        next v u hu hv =>
          obtain ⟨⟨v', ⟨u', hu'⟩⟩, hv', e'⟩ := sim_some ih hv
          rw [hv']
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          dsimp only
          split
          next w hr =>
            have e3 := restOfLineAt?_some hr
            split
            next w' hr' =>
              rw [e3] at hr'
              cases hr'
              simp only [Option.map_some, commentLinesAt_rest]
            next hr' => rw [e3] at hr'; cases hr'
          next hr =>
            have e3 := restOfLineAt?_none hr
            split
            next w' hr' => rw [e3] at hr'; cases hr'
            next => rfl
        next hv => rw [sim_none ih hv]; rfl
    · have hw' : ¬p.rest.head?.any white = true := by rw [← anyAt_rest]; exact hw
      rw [dite_eq_right hw, dite_eq_right hw']
      rfl
  · split
    next t hr =>
      have e3 := restOfLineAt?_some hr
      split
      next t' hr' =>
        rw [e3] at hr'
        cases hr'
        have hle : p ≤ commentLinesAt t := Std.le_trans (le_of_restOfLineAt? hr) (le_commentLinesAt t)
        exact blockLines_rest n out d (commentLinesAt_rest t)
      next hr' => rw [e3] at hr'; cases hr'
    next hr =>
      have e3 := restOfLineAt?_none hr
      split
      next t' hr' => rw [e3] at hr'; cases hr'
      next => rfl
termination_by (p.rest.length, 2)
decreasing_by exact lex_right (rest_length_le hle) (by decide)

theorem blockLines_rest (n : Int) (out : Bool) (d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (blockLines n out d p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      (Model.blockLines n out d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  subst h
  rw [blockLines, Model.blockLines.eq_1]
  refine map_orElse ?_ (map_orElse ?_ (map_orElse ?_ (map_orElse ?_ ?_)))
  · split
    next q hq =>
      have e := linePrefixAt?_some hq
      split
      next c t hn =>
        rw [next?_some.mp hn] at e
        by_cases h₁ : c = '|'
        · subst h₁
          rw [ite_eq_left rfl]
          symm
          split
          next t' hp' =>
            rw [e] at hp'
            cases hp'
            symm
            split
            next text r hl' =>
              have e3 := literalAt?_some hl'
              split
              next text' r' hl'' => rw [e3] at hl''; cases hl''; rfl
              next hl'' => rw [e3] at hl''; cases hl''
            next hl' =>
              have e3 := literalAt?_none hl'
              split
              next text' r' hl'' => rw [e3] at hl''; cases hl''
              next => rfl
          next hp' => exact absurd e (hp' _)
        · rw [ite_eq_right h₁]
          split
          next t' hp' => rw [e] at hp'; exact absurd (List.cons.inj (Option.some.inj hp')).1 h₁
          next => rfl
      next hn =>
        rw [next?_none.mp hn] at e
        split
        next t' hp' => rw [e] at hp'; cases hp'
        next => rfl
    next hq =>
      have e := linePrefixAt?_none hq
      split
      next t' hp' => rw [e] at hp'; cases hp'
      next => rfl
  · rw [seqStartAt_eq, spacesAt_rest, indentAt_eq]
    by_cases hc : seqStart (p.rest.drop (indentOf p.rest)) = true ∧ n + (if out then 0 else 1) ≤ (indentOf p.rest : Int) ∧
        d ≠ 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hle : p ≤ spacesAt p := le_spacesAt p
      exact sim_map (seqFrom_rest (indentOf p.rest) (d - 1) [] (spacesAt_rest p)) (fun y => (.array y.1.toArray, y.2))
        (fun _ => rfl) (fun _ => rfl)
    · rw [ite_eq_right hc, ite_eq_right hc]
      rfl
  · rw [indentAt_eq]
    by_cases hc : n + 1 ≤ (indentOf p.rest : Int) ∧ d ≠ 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hle : p ≤ spacesAt p := le_spacesAt p
      exact sim_bind (mapFrom_rest (indentOf p.rest) (d - 1) [] (spacesAt_rest p))
        (fun y => (table? y.1).map fun v => (v, y.2))
        (fun a => by cases table? a.1 <;> rfl) (fun b => by cases table? b.1 <;> rfl)
    · rw [ite_eq_right hc, ite_eq_right hc]
      rfl
  · split
    next t hq =>
      have e := linePrefixAt?_some hq
      symm
      split
      next t' hp' =>
        rw [e] at hp'
        cases hp'
        symm
        dsimp only
        have ih := flowNode_rest (n + 1) false d (p₀ := p₀) (p := t) (hp := Std.le_trans hp (le_of_linePrefixAt? hq))
          (l₀ := l₀) rfl (hl := Nat.le_trans (linePrefix?_length e) hl)
        split
        next v u hu hv =>
          obtain ⟨⟨v', ⟨u', hu'⟩⟩, hv', e'⟩ := sim_some ih hv
          rw [hv']
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          dsimp only
          split
          next w hr =>
            have e3 := restOfLineAt?_some hr
            split
            next w' hr' =>
              rw [e3] at hr'
              cases hr'
              simp only [Option.map_some, commentLinesAt_rest]
            next hr' => rw [e3] at hr'; cases hr'
          next hr =>
            have e3 := restOfLineAt?_none hr
            split
            next w' hr' => rw [e3] at hr'; cases hr'
            next => rfl
        next hv => rw [sim_none ih hv]; rfl
      next hp' => rw [e] at hp'; cases hp'
    next hq =>
      have e := linePrefixAt?_none hq
      split
      next t' hp' => rw [e] at hp'; cases hp'
      next => rfl
  · have hc_iff : (p = s.endPos ∨ ((indentAt p : Int) ≤ n ∧
          ¬(out = true ∧ (indentAt p : Int) = n ∧ seqStartAt (spacesAt p) = true))) ↔
        (p.rest = [] ∨ ((indentOf p.rest : Int) ≤ n ∧
          ¬(out = true ∧ (indentOf p.rest : Int) = n ∧ seqStart (p.rest.drop (indentOf p.rest)) = true))) := by
      rw [rest_eq_nil, indentAt_eq, seqStartAt_eq, spacesAt_rest]
    by_cases hc : p.rest = [] ∨ ((indentOf p.rest : Int) ≤ n ∧
        ¬(out = true ∧ (indentOf p.rest : Int) = n ∧ seqStart (p.rest.drop (indentOf p.rest)) = true))
    · rw [ite_eq_left (hc_iff.mpr hc), ite_eq_left hc]
      rfl
    · rw [ite_eq_right (fun e => hc (hc_iff.mp e)), ite_eq_right hc]
      rfl
termination_by (p.rest.length, 1)
decreasing_by all_goals exact lex_right (rest_length_le hle) (by decide)

theorem seqFrom_rest (k d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List Value) {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (seqFrom k d p₀ p hp acc).map (fun x => (x.1, x.2.1.rest)) =
      (Model.seqFrom k d l₀ l hl acc).map (fun x => (x.1, x.2.1)) := by
  rw [seqFrom]
  split
  next c t hn =>
    have e : l = c :: t.rest := h ▸ next?_some.mp hn
    subst e
    dsimp only
    by_cases hc : c = '-'
    · subst hc
      rw [ite_eq_left rfl, Model.seqFrom.eq_1]
      dsimp only
      have hlt : t.rest.length < p.rest.length := rest_length_lt (lt_of_next? hn)
      have ih := seqEntry_rest k d (p₀ := t) (p := t) (hp := Std.le_refl t) (l₀ := t.rest) rfl (hl := Nat.le_refl _)
      split
      next x r hr hv =>
        obtain ⟨⟨x', ⟨r', hr'⟩⟩, hv', e'⟩ := sim_some ih hv
        rw [hv']
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        dsimp only
        rw [indentAt_eq, seqStartAt_eq, dropAt_rest]
        by_cases hc : indentOf r.rest = k ∧ seqStart (r.rest.drop k) = true
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hlt' : (dropAt r k).rest.length < p.rest.length :=
            rest_length_lt (Std.lt_of_lt_of_le (lt_of_next? hn) (Std.le_trans hr (le_dropAt r k)))
          exact seqFrom_rest k d (x' :: acc) (dropAt_rest r k)
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
      next hv => rw [sim_none ih hv]; rfl
    · have hc' : ∀ t' : List Char, c :: t.rest ≠ '-' :: t' := fun _ e => hc (List.cons.inj e).1
      rw [ite_eq_right hc, Model.seqFrom.eq_2 _ _ _ _ _ _ (fun t' _ e _ => hc' t' e)]
      rfl
  next hn =>
    have e : l = [] := h ▸ next?_none.mp hn
    subst e
    have hn' : ∀ t' : List Char, ([] : List Char) ≠ '-' :: t' := fun _ e => nomatch e
    rw [Model.seqFrom.eq_2 _ _ _ _ _ _ (fun t' _ e _ => hn' t' e)]
    rfl
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

theorem seqEntry_rest (k d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (seqEntry k d p₀ p hp).map (fun x => (x.1, x.2.1.rest)) =
      (Model.seqEntry k d l₀ l hl).map (fun x => (x.1, x.2.1)) := by
  subst h
  rw [seqEntry, Model.seqEntry.eq_1]
  refine map_orElse ?_ (map_orElse ?_ ?_)
  · have hc_iff : (1 ≤ indentAt p ∧ seqStartAt (spacesAt p) = true ∧ d ≠ 0) ↔
        (1 ≤ indentOf p.rest ∧ seqStart (p.rest.drop (indentOf p.rest)) = true ∧ d ≠ 0) := by
      rw [indentAt_eq, seqStartAt_eq, spacesAt_rest]
    by_cases hc : 1 ≤ indentOf p.rest ∧ seqStart (p.rest.drop (indentOf p.rest)) = true ∧ d ≠ 0
    · rw [dite_eq_left (hc_iff.mpr hc), dite_eq_left hc]
      dsimp only
      have hlt : (spacesAt p).rest.length < p.rest.length := rest_length_lt (lt_spacesAt (hc_iff.mpr hc).1)
      simp only [indentAt_eq]
      exact sim_map (seqFrom_rest (k + 1 + indentOf p.rest) (d - 1) [] (spacesAt_rest p))
        (fun y => (.array y.1.toArray, y.2)) (fun _ => rfl) (fun _ => rfl)
    · rw [dite_eq_right (fun e => hc (hc_iff.mp e)), dite_eq_right hc]
      rfl
  · have hc_iff : (1 ≤ indentAt p ∧ d ≠ 0) ↔ (1 ≤ indentOf p.rest ∧ d ≠ 0) := by
      rw [indentAt_eq]
    by_cases hc : 1 ≤ indentOf p.rest ∧ d ≠ 0
    · rw [dite_eq_left (hc_iff.mpr hc), dite_eq_left hc]
      dsimp only
      have hlt : (spacesAt p).rest.length < p.rest.length := rest_length_lt (lt_spacesAt (hc_iff.mpr hc).1)
      simp only [indentAt_eq]
      exact sim_bind (mapFrom_rest (k + 1 + indentOf p.rest) (d - 1) [] (spacesAt_rest p))
        (fun y => (table? y.1).map fun v => (v, y.2))
        (fun a => by cases table? a.1 <;> rfl) (fun b => by cases table? b.1 <;> rfl)
    · rw [dite_eq_right (fun e => hc (hc_iff.mp e)), dite_eq_right hc]
      rfl
  · exact blockAfter_rest k false d rfl
termination_by (p.rest.length, 3)
decreasing_by all_goals first | exact lex_left (by assumption) | exact lex_right (Nat.le_refl _) (by decide)

theorem mapFrom_rest (k d : Nat) {p₀ p : s.Pos} {hp : p₀ ≤ p} (acc : List (String × Value)) {l₀ l : List Char}
    (h : p.rest = l) {hl : l.length ≤ l₀.length} :
    (mapFrom k d p₀ p hp acc).map (fun x => (x.1, x.2.1.rest)) =
      (Model.mapFrom k d l₀ l hl acc).map (fun x => (x.1, x.2.1)) := by
  subst h
  rw [mapFrom, Model.mapFrom.eq_1]
  have hk := mapKeyAt?_rest p
  split
  next key u hm =>
    have e : Model.mapKey? p.rest = some (key, u.rest) := by rw [← hk, hm]; rfl
    symm
    split
    next key' u' hm' =>
      rw [e] at hm'
      cases hm'
      symm
      dsimp only
      have hlt : u.rest.length < p.rest.length := rest_length_lt (lt_of_mapKeyAt? hm)
      have ih := blockAfter_rest k true d (p₀ := u) (p := u) (hp := Std.le_refl u) (l₀ := u.rest) rfl
        (hl := Nat.le_refl _)
      split
      next v r hr hv =>
        obtain ⟨⟨v', ⟨r', hr'⟩⟩, hv', e'⟩ := sim_some ih hv
        rw [hv']
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        dsimp only
        split
        next u'' hl' =>
          have e3 := lineAtAt_some hl'
          split
          next u3 hl'' =>
            rw [e3] at hl''
            cases hl''
            have hlt' : u''.rest.length < p.rest.length :=
              rest_length_lt (Std.lt_of_lt_of_le (lt_of_mapKeyAt? hm) (Std.le_trans hr (le_of_lineAtAt? hl')))
            exact mapFrom_rest k d ((key, v') :: acc) rfl
          next hl'' => rw [e3] at hl''; cases hl''
        next hl' =>
          have e3 := lineAtAt_none hl'
          split
          next u3 hl'' => rw [e3] at hl''; cases hl''
          next => rfl
      next hv => rw [sim_none ih hv]; rfl
    next hm' => rw [e] at hm'; cases hm'
  next hm =>
    have e : Model.mapKey? p.rest = none := by rw [← hk, hm]; rfl
    split
    next key' u' hm' => rw [e] at hm'; cases hm'
    next => rfl
termination_by (p.rest.length, 0)
decreasing_by all_goals exact lex_left (by assumption)

end

/-! ### Texts -/

theorem finish_rest {p₀ : s.Pos} {l₀ : List Char} {o : Option (Value × After p₀)} {o' : Option (Value × Rest l₀)}
    (e : o.map (fun x => (x.1, x.2.1.rest)) = o'.map (fun x => (x.1, x.2.1))) : finish o = Model.finish o' := by
  unfold finish Model.finish
  cases o with
  | none => rw [sim_none e rfl]; rfl
  | some x =>
    obtain ⟨y, hy, e'⟩ := sim_some e rfl
    subst hy
    simp only [Option.bind_some]
    simp only [Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    have hc : commentLinesAt x.2.1 = s.endPos ↔ commentLines y.2.1 = [] := by
      rw [← rest_eq_nil, commentLinesAt_rest, e2]
    by_cases h : commentLines y.2.1 = []
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h, e1]
    · rw [ite_eq_right (fun e => h (hc.mp e)), ite_eq_right h]

theorem document_rest (d : Nat) (doc : Slice) : document d doc = Model.document d doc.startPos.rest := by
  unfold document Model.document
  rw [markerAt_eq]
  by_cases hm : marker doc.startPos.rest = true
  · rw [ite_eq_left hm, ite_eq_left hm]
    split
    next t hm3 =>
      rw [matchAt?_some.mp hm3]
      simp only [List.cons_append, List.nil_append]
      exact finish_rest (blockAfter_rest (-1) false d rfl)
    next hm3 =>
      split
      next t' e' => exact absurd e' (matchAt?_none.mp hm3 t')
      next => rfl
  · rw [ite_eq_right hm, ite_eq_right hm]
    by_cases he : doc.startPos.rest = []
    · rw [ite_eq_left (rest_eq_nil.mp he), ite_eq_left he]
    · rw [ite_eq_right (fun e => he (rest_eq_nil.mpr e)), ite_eq_right he]
      exact finish_rest (blockLines_rest (-1) false d rfl)

theorem endsAt_eq (p : s.Pos) : endsAt p = Model.ends p.rest := by
  rw [endsAt]
  by_cases hp : p = s.endPos
  · rw [ite_eq_left hp, hp, rest_endPos, Model.ends.eq_1]
  · rw [ite_eq_right hp]
    split
    next t hm =>
      rw [matchAt?_some.mp hm]
      simp only [List.cons_append, List.nil_append]
      rw [Model.ends.eq_2]
      split
      next r hr =>
        have e3 := restOfLineAt?_some hr
        split
        next r' hr' =>
          rw [e3] at hr'
          cases hr'
          have hlt : p < commentLinesAt r := Std.lt_of_lt_of_le (lt_of_matchAt? hm (by simp))
            (Std.le_trans (le_of_restOfLineAt? hr) (le_commentLinesAt r))
          rw [endsAt_eq (commentLinesAt r), commentLinesAt_rest]
        next hr' => rw [e3] at hr'; cases hr'
      next hr =>
        have e3 := restOfLineAt?_none hr
        split
        next r' hr' => rw [e3] at hr'; cases hr'
        next => rfl
    next hm =>
      have h₁ : p.rest = [] → False := fun e => hp (rest_eq_nil.mp e)
      have h₂ : ∀ t, p.rest = '.' :: '.' :: '.' :: t → False := fun t e => matchAt?_none.mp hm t e
      rw [Model.ends.eq_3 _ h₁ h₂]
termination_by p
decreasing_by exact hlt

theorem bomAt_rest (p : s.Pos) : (bomAt p).rest = Model.dropBom p.rest := by
  unfold bomAt
  split
  next c q hn =>
    by_cases hc : c = '\uFEFF'
    · subst hc
      rw [ite_eq_left rfl, next?_some.mp hn, Model.dropBom.eq_1]
    · have hc' : ∀ t : List Char, c :: q.rest = '\uFEFF' :: t → False := fun _ e => hc (List.cons.inj e).1
      rw [ite_eq_right hc, next?_some.mp hn, Model.dropBom.eq_2 _ hc']
  next hn =>
    have hn' : ∀ t : List Char, p.rest = '\uFEFF' :: t → False := fun t e => by rw [next?_none.mp hn] at e; cases e
    rw [Model.dropBom.eq_2 _ hn']

/-- The reader reads a text as the model reads its characters. -/
theorem text_eq (d : Nat) (t : String) : text d t.toSlice = Model.text d t.toList := by
  unfold text textFrom Model.text
  rw [endsAt_eq, document_rest, rest_startPos, splitAt_document, splitAt_rest, commentLinesAt_rest, bomAt_rest,
    rest_toSlice]

end ExactJSON.YAML

end
