module

public import ExactJSON.Framing
public import ExactJSON.ReadLaws
public import ExactJSON.Codec

public section

namespace ExactJSON

universe u v w

variable {σ : Type u} {ε : Type v} {β : Type w}

private def current (step : σ → UInt8 → Except ε σ) : Lines σ → Except ε σ
  | .reading _ s _ => .ok s
  | .failed _ b y => step b y

private def startOf : Lines σ → σ
  | .reading s₀ _ _ => s₀
  | .failed s₀ _ _ => s₀

private def pendingOf : Lines σ → Bool
  | .reading _ _ p => p
  | .failed _ _ _ => true

private def Good (step : σ → UInt8 → Except ε σ) : Lines σ → Prop
  | .reading _ _ _ => True
  | .failed _ b y => ∃ e, step b y = .error e

private theorem step_other (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (l : Lines σ)
    (hl : Good step l) {x : UInt8} (hx : x ≠ 10) :
    (Lines.step step finish l x).2 = none ∧ Good step (Lines.step step finish l x).1 ∧
      startOf (Lines.step step finish l x).1 = startOf l ∧
      current step (Lines.step step finish l x).1 = current step l >>= (step · x) ∧
      pendingOf (Lines.step step finish l x).1 = true := by
  cases l with
  | reading s₀ s p =>
    cases h : step s x with
    | ok s' => simp [Lines.step, hx, h, Good, startOf, current, pendingOf, bind, Except.bind]
    | error e => simp [Lines.step, hx, h, Good, startOf, current, pendingOf, bind, Except.bind]
  | failed s₀ b y =>
    obtain ⟨e, he⟩ := hl
    simp [Lines.step, hx, he, Good, startOf, current, pendingOf, bind, Except.bind]

private theorem step_ten (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (l : Lines σ) :
    Lines.step step finish l 10 = (Lines.start (startOf l), some ((current step l).bind finish)) := by
  cases l <;> simp [Lines.step, Lines.start, startOf, current, Except.bind]

private theorem finish_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (l : Lines σ) :
    Lines.finish step finish l = if pendingOf l then some ((current step l).bind finish) else none := by
  cases l with
  | reading _ s p => cases p <;> rfl
  | failed _ b y => rfl

private theorem outputs_line (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    ∀ (xs : List UInt8) (l : Lines σ), Good step l → 10 ∉ xs →
      (Lines.outputs (Lines.step step finish) l xs).2 = [] ∧ Good step (Lines.outputs (Lines.step step finish) l xs).1 ∧
        startOf (Lines.outputs (Lines.step step finish) l xs).1 = startOf l ∧
        current step (Lines.outputs (Lines.step step finish) l xs).1 = current step l >>= (xs.foldlM step ·) ∧
        pendingOf (Lines.outputs (Lines.step step finish) l xs).1 = (pendingOf l || !xs.isEmpty)
  | [], l, hl, _ => by simp [Lines.outputs, hl]
  | x :: xs, l, hl, hx => by
    have hx0 : x ≠ 10 := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : 10 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    obtain ⟨h2, hg, hs, hc, hp⟩ := step_other step finish l hl hx0
    obtain ⟨i2, ig, is, ic, ip⟩ := outputs_line step finish xs _ hg hxs
    refine ⟨by simp [Lines.outputs, h2, i2], ig, is.trans hs, ?_, ?_⟩
    · simp only [Lines.outputs]
      rw [ic, hc, bind_assoc]
      simp [List.foldlM_cons]
    · simp only [Lines.outputs]
      rw [ip, hp]
      simp

theorem Lines.outputs_append {ο : Type v} (step : σ → UInt8 → σ × Option ο) :
    ∀ (s : σ) (a b : List UInt8), Lines.outputs step s (a ++ b) =
      ((Lines.outputs step (Lines.outputs step s a).1 b).1,
        (Lines.outputs step s a).2 ++ (Lines.outputs step (Lines.outputs step s a).1 b).2)
  | _, [], _ => by simp [Lines.outputs]
  | s, x :: a, b => by simp [Lines.outputs, Lines.outputs_append step (step s x).1 a b]

private theorem outputs_lines (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ) :
    ∀ (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest) =
        ((Lines.outputs (Lines.step step finish) (Lines.start s₀) rest).1,
          lines.map fun l => (l.foldlM step s₀).bind finish)
  | [], rest, _, hrest => by
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    exact Prod.ext rfl (outputs_line step finish rest (Lines.start s₀) trivial hrest).1
  | l :: ls, rest, hlines, hrest => by
    have hl : 10 ∉ l := hlines l (List.mem_cons_self ..)
    have hls : ∀ m ∈ ls, 10 ∉ m := fun m hm => hlines m (List.mem_cons_of_mem _ hm)
    obtain ⟨o2, -, os, oc, -⟩ := outputs_line step finish l (Lines.start s₀) trivial hl
    have hsplit : ((l :: ls).map (· ++ [10])).flatten ++ rest = l ++ 10 :: ((ls.map (· ++ [10])).flatten ++ rest) := by
      simp
    have hst : startOf (Lines.start s₀) = s₀ := rfl
    have hcur : current step (Lines.start s₀) = .ok s₀ := rfl
    rw [hsplit, Lines.outputs_append, o2]
    simp only [Lines.outputs, step_ten, os, oc, hst, hcur]
    rw [outputs_lines step finish s₀ ls rest hls hrest]
    simp [bind, Except.bind]

theorem lines_stream {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
      lines.map fun l => (l.foldlM step s₀).bind finish := by
  rw [outputs_lines step finish s₀ lines rest hlines hrest]

theorem lines_finish {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    Lines.finish step finish
        (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).1 =
      if rest = [] then none else some ((rest.foldlM step s₀).bind finish) := by
  rw [outputs_lines step finish s₀ lines rest hlines hrest]
  obtain ⟨-, -, -, oc, op⟩ := outputs_line step finish rest (Lines.start s₀) trivial hrest
  rw [finish_eq, oc, op]
  cases rest <;> simp [pendingOf, Lines.start, current, bind, Except.bind]

theorem lines_stream_rejects_silent :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (Lines.outputs
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (l : Lines σ) (_ : UInt8) => ((l, none) : Lines σ × Option (Except ε β))) step finish)
          (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  intro h
  have := h (σ := PUnit) (ε := PUnit) (β := PUnit) (fun _ _ => .ok ⟨⟩) (fun _ => .ok ⟨⟩) ⟨⟩ [[]] [] (by simp)
    (by simp)
  simp [Lines.outputs] at this

theorem lines_stream_rejects_at_end :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (Lines.outputs
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (l : Lines σ) (x : UInt8) => (((Lines.step step finish l x).1, none) : Lines σ × Option (Except ε β)))
            step finish)
          (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  intro h
  have := h (σ := PUnit) (ε := PUnit) (β := PUnit) (fun _ _ => .ok ⟨⟩) (fun _ => .ok ⟨⟩) ⟨⟩ [[]] [] (by simp)
    (by simp)
  simp [Lines.outputs] at this

theorem lines_stream_rejects_unrestarted :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (@Lines.outputs ((fun (τ : Type u) => τ) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (s : σ) (x : UInt8) =>
            ((if x = 10 then (s, some (finish s)) else ((step s x).toOption.getD s, none)) :
              σ × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (s : σ) => s) s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
        lines.map fun l => (l.foldlM step s₀).bind finish := by
  intro h
  have := congrArg (List.map fun r => r.toOption.map ULift.down)
    (h (σ := ULift Nat) (ε := PUnit) (β := ULift Nat) (fun n _ => .ok ⟨n.down + 1⟩) (fun n => .ok ⟨n.down⟩) ⟨0⟩
      [[0], [0]] [] (by decide) (by decide))
  revert this
  decide

theorem lines_finish_rejects_none :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      (fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β) (_ : Lines σ) =>
          (none : Option (Except ε β))) step finish
          (Lines.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).1 =
        if rest = [] then none else some ((rest.foldlM step s₀).bind finish) := by
  intro h
  have := h (σ := PUnit) (ε := PUnit) (β := PUnit) (fun _ _ => .ok ⟨⟩) (fun _ => .ok ⟨⟩) ⟨⟩ [] [0] (by simp)
    (by decide)
  simp at this

private theorem startOf_step (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (l : Lines σ) (x : UInt8) :
    startOf (Lines.step step finish l x).1 = startOf l := by
  by_cases hx : x = 10
  · subst hx
    rw [step_ten]
    rfl
  · cases l with
    | reading s₀ s p => cases h : step s x <;> simp [Lines.step, hx, h, startOf]
    | failed s₀ b y => simp [Lines.step, hx, startOf]

private theorem startOf_outputs (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    ∀ (xs : List UInt8) (l : Lines σ), startOf (Lines.outputs (Lines.step step finish) l xs).1 = startOf l
  | [], _ => rfl
  | x :: xs, l => by
    simp only [Lines.outputs]
    rw [startOf_outputs step finish xs, startOf_step]

theorem lines_reset {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (p : List UInt8) :
    (Lines.outputs (Lines.step step finish) (Lines.start s₀) (p ++ [10])).1 = Lines.start s₀ := by
  rw [Lines.outputs_append]
  simp only [Lines.outputs, step_ten, startOf_outputs]
  rfl

theorem lines_reset_rejects_counting :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (_ : Type u) => ULift.{u} Nat) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (n : ULift.{u} Nat) (x : UInt8) =>
            ((if x = 10 then (⟨n.down + 1⟩, none) else (n, none)) : ULift.{u} Nat × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (_ : σ) => (⟨0⟩ : ULift.{u} Nat)) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (_ : σ) => (⟨0⟩ : ULift.{u} Nat)) s₀ := by
  intro h
  have := congrArg ULift.down
    (h (σ := PUnit) (ε := PUnit) (β := PUnit) (fun _ _ => .ok ⟨⟩) (fun _ => .ok ⟨⟩) ⟨⟩ [])
  revert this
  decide

theorem lines_reset_rejects_keeping_bytes :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (_ : Type u) => ULift.{u} (List UInt8)) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (_ : σ → UInt8 → Except ε σ) (_ : σ → Except ε β)
              (bs : ULift.{u} (List UInt8)) (x : UInt8) =>
            ((⟨bs.down ++ [x]⟩, none) : ULift.{u} (List UInt8) × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (_ : σ) => (⟨[]⟩ : ULift.{u} (List UInt8))) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (_ : σ) => (⟨[]⟩ : ULift.{u} (List UInt8))) s₀ := by
  intro h
  have := congrArg ULift.down
    (h (σ := PUnit) (ε := PUnit) (β := PUnit) (fun _ _ => .ok ⟨⟩) (fun _ => .ok ⟨⟩) ⟨⟩ [])
  revert this
  decide

theorem lines_reset_rejects_unrestarted :
    ¬ ∀ {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ)
      (p : List UInt8),
      (@Lines.outputs ((fun (τ : Type u) => τ) σ) (Except ε β)
          ((fun {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β)
              (s : σ) (x : UInt8) =>
            ((if x = 10 then (s, some (finish s)) else ((step s x).toOption.getD s, none)) :
              σ × Option (Except ε β))) step finish)
          ((fun {σ : Type u} (s : σ) => s) s₀) (p ++ [10])).1 =
        (fun {σ : Type u} (s : σ) => s) s₀ := by
  intro h
  have := congrArg ULift.down
    (h (σ := ULift Nat) (ε := PUnit) (β := ULift Nat) (fun n _ => .ok ⟨n.down + 1⟩) (fun n => .ok ⟨n.down⟩) ⟨0⟩ [0])
  revert this
  decide

private theorem feed_list (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) :
    ∀ (xs : List UInt8) (l : Lines σ) (acc : Array (Except ε β)),
      xs.foldl (fun acc x =>
          let r := Lines.step step finish acc.1 x
          (r.1, r.2.elim acc.2 acc.2.push)) (l, acc) =
        ((Lines.outputs (Lines.step step finish) l xs).1,
          acc ++ (Lines.outputs (Lines.step step finish) l xs).2.toArray)
  | [], l, acc => by simp [Lines.outputs]
  | x :: xs, l, acc => by
    rw [List.foldl_cons]
    simp only
    rw [feed_list step finish xs]
    cases h : (Lines.step step finish l x).2 <;> simp [Lines.outputs, h]

theorem Lines.feed_eq (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) [Lines.Bulk step] (l : Lines σ)
    (b : ByteArray) :
    Lines.feed step finish l b =
      ((Lines.outputs (Lines.step step finish) l b.data.toList).1,
        (Lines.outputs (Lines.step step finish) l b.data.toList).2.toArray) := by
  unfold Lines.feed ByteArray.foldl
  rw [byteArray_foldlM]
  have := feed_list step finish b.data.toList l #[]
  simp only [Array.empty_append] at this
  rw [← this, List.foldlM_pure]
  rfl

private theorem split_lines : ∀ xs : List UInt8, ∃ (lines : List (List UInt8)) (rest : List UInt8),
    xs = (lines.map (· ++ [10])).flatten ++ rest ∧ (∀ l ∈ lines, 10 ∉ l) ∧ 10 ∉ rest
  | [] => ⟨[], [], by simp, by simp, by simp⟩
  | x :: xs => by
    obtain ⟨lines, rest, rfl, hlines, hrest⟩ := split_lines xs
    by_cases hx : x = 10
    · subst hx
      exact ⟨[] :: lines, rest, by simp, by simpa using hlines, hrest⟩
    · cases lines with
      | nil => exact ⟨[], x :: rest, by simp, by simp, by simp [Ne.symm hx, hrest]⟩
      | cons l ls =>
        refine ⟨(x :: l) :: ls, rest, by simp, ?_, hrest⟩
        intro m hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · simp [Ne.symm hx, hlines l (List.mem_cons_self ..)]
        · exact hlines m (List.mem_cons_of_mem _ hm)

private theorem mapM_ok {α γ ε : Type} (f : α → Except ε γ) :
    ∀ (l : List α) (ys : List γ), l.mapM f = .ok ys ↔ l.map f = ys.map .ok
  | [], ys => by cases ys <;> simp [pure, Except.pure]
  | x :: l, ys => by
    rw [List.mapM_cons]
    cases hx : f x with
    | error e =>
      cases ys <;> simp [hx, bind, Except.bind]
    | ok y =>
      cases hl : l.mapM f with
      | error e =>
        have := (mapM_ok f l)
        cases ys with
        | nil => simp [hx, bind, Except.bind]
        | cons z zs =>
          simp only [hx, bind, Except.bind, List.map_cons, List.cons.injEq, Except.ok.injEq, reduceCtorEq,
            false_iff, not_and]
          intro _ hm
          cases ((this zs).mpr hm).symm.trans hl
      | ok ws =>
        have := (mapM_ok f l ws).mp hl
        cases ys with
        | nil => simp [hx, bind, Except.bind, pure, Except.pure]
        | cons z zs =>
          simp only [hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq, List.cons.injEq, List.map_cons]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, this⟩
          · rintro ⟨rfl, h⟩
            refine ⟨rfl, ?_⟩
            have h' := (mapM_ok f l zs).mpr h
            rw [hl] at h'
            cases h'
            rfl

private theorem read_list (sp : Spelling) (maxDepth : Nat) (l : List UInt8) :
    (l.foldlM Reader.step (Reader.start sp maxDepth)).bind Reader.finish = Value.read sp maxDepth ⟨l.toArray⟩ := by
  rw [Value.read, Reader.feed, byteArray_foldlM]
  rfl

theorem readLines_stream (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (vs : Array Value)
    (hend : ∀ x ∈ b.data.toList.getLast?, x = 10) :
    Value.readLines sp maxDepth b = .ok vs ↔
      (Lines.outputs (Lines.step Reader.step Reader.finish) (Value.readStream sp maxDepth) b.data.toList).2 =
        vs.toList.map .ok := by
  rw [readLines_framing]
  constructor
  · rintro ⟨lines, hb, hlines, hmap⟩
    have hb' : b.data.toList = ((lines.map (·.data.toList)).map (· ++ [10])).flatten ++ [] := by
      rw [hb]; simp [Function.comp_def]
    rw [Value.readStream, hb', lines_stream _ _ _ _ [] (by simpa using hlines) (by simp)]
    rw [← (mapM_ok _ lines vs.toList).mp hmap]
    simp only [List.map_map]
    congr 1
    funext l
    simp only [Function.comp, read_list]
  · intro hout
    obtain ⟨lines, rest, hb, hlines, hrest⟩ := split_lines b.data.toList
    have hr : rest = [] := by
      rcases List.eq_nil_or_concat rest with h | ⟨L, x, h⟩
      · exact h
      · have hlast : b.data.toList.getLast? = some x := by
          rw [hb, h, List.concat_eq_append, ← List.append_assoc, List.getLast?_concat]
        have hx : x = 10 := hend x (by rw [hlast]; exact rfl)
        have hmem : x ∈ rest := by
          rw [h, List.concat_eq_append]
          exact List.mem_append_right L (List.mem_singleton_self x)
        exact absurd (hx ▸ hmem) hrest
    subst hr
    refine ⟨lines.map fun l => ⟨l.toArray⟩, by rw [hb]; simp [Function.comp_def], by simpa using hlines, ?_⟩
    rw [mapM_ok]
    rw [Value.readStream, hb, lines_stream _ _ _ _ [] hlines hrest] at hout
    rw [← hout]
    simp only [List.map_map]
    congr 1
    funext l
    simp only [Function.comp, read_list]

private theorem foldlM_mapError {ε' : Type w} (step : σ → UInt8 → Except ε σ) (g : ε → ε') :
    ∀ (l : List UInt8) (s : σ), l.foldlM (fun r x => (step r x).mapError g) s = (l.foldlM step s).mapError g
  | [], s => rfl
  | x :: l, s => by
    simp only [List.foldlM_cons]
    cases h : step s x with
    | error e => rfl
    | ok s' => exact foldlM_mapError step g l s'

theorem decode_stream {α : Type u} [FromValue α] (maxDepth : Nat) (l : List UInt8) :
    (l.foldlM Reader.stepText (Reader.start .canonical maxDepth)).bind Reader.decode =
      decode (α := α) maxDepth ⟨l.toArray⟩ := by
  have hstep : Reader.stepText = fun r x => (Reader.step r x).mapError ReadError.text := rfl
  rw [hstep, foldlM_mapError, decode, ← read_list]
  cases h : l.foldlM Reader.step (Reader.start .canonical maxDepth) with
  | error e => rfl
  | ok r =>
    cases hf : Reader.finish r with
    | error e => simp [Reader.decode, hf, Except.mapError, Except.bind]
    | ok v => simp [Reader.decode, hf, Except.mapError, Except.bind]

end ExactJSON
