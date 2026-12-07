module

public import ExactJSON.Framing
public import ExactJSON.ReadLaws
public import ExactJSON.Codec
meta import ExactJSON.Kill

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
      (FramedReader.outputs (Lines.step step finish) l xs).2 = [] ∧ Good step (FramedReader.outputs (Lines.step step finish) l xs).1 ∧
        startOf (FramedReader.outputs (Lines.step step finish) l xs).1 = startOf l ∧
        current step (FramedReader.outputs (Lines.step step finish) l xs).1 = current step l >>= (xs.foldlM step ·) ∧
        pendingOf (FramedReader.outputs (Lines.step step finish) l xs).1 = (pendingOf l || !xs.isEmpty)
  | [], l, hl, _ => by simp [FramedReader.outputs, hl]
  | x :: xs, l, hl, hx => by
    have hx0 : x ≠ 10 := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : 10 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    obtain ⟨h2, hg, hs, hc, hp⟩ := step_other step finish l hl hx0
    obtain ⟨i2, ig, is, ic, ip⟩ := outputs_line step finish xs _ hg hxs
    refine ⟨by simp [FramedReader.outputs, h2, i2], ig, is.trans hs, ?_, ?_⟩
    · simp only [FramedReader.outputs]
      rw [ic, hc, bind_assoc]
      simp [List.foldlM_cons]
    · simp only [FramedReader.outputs]
      rw [ip, hp]
      simp

theorem FramedReader.outputs_append {ο : Type v} (step : σ → UInt8 → σ × Option ο) :
    ∀ (s : σ) (a b : List UInt8), FramedReader.outputs step s (a ++ b) =
      ((FramedReader.outputs step (FramedReader.outputs step s a).1 b).1,
        (FramedReader.outputs step s a).2 ++ (FramedReader.outputs step (FramedReader.outputs step s a).1 b).2)
  | _, [], _ => by simp [FramedReader.outputs]
  | s, x :: a, b => by simp [FramedReader.outputs, FramedReader.outputs_append step (step s x).1 a b]

private theorem outputs_lines (step : σ → UInt8 → Except ε σ) (finish : σ → Except ε β) (s₀ : σ) :
    ∀ (lines : List (List UInt8)) (rest : List UInt8), (∀ l ∈ lines, 10 ∉ l) → 10 ∉ rest →
      FramedReader.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest) =
        ((FramedReader.outputs (Lines.step step finish) (Lines.start s₀) rest).1,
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
    rw [hsplit, FramedReader.outputs_append, o2]
    simp only [FramedReader.outputs, step_ten, os, oc, hst, hcur]
    rw [outputs_lines step finish s₀ ls rest hls hrest]
    simp [bind, Except.bind]

private theorem stream_steps {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    (FramedReader.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).2 =
      lines.map fun l => (l.foldlM step s₀).bind finish := by
  rw [outputs_lines step finish s₀ lines rest hlines hrest]

private theorem finish_steps {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (lines : List (List UInt8)) (rest : List UInt8) (hlines : ∀ l ∈ lines, 10 ∉ l)
    (hrest : 10 ∉ rest) :
    Lines.finish step finish
        (FramedReader.outputs (Lines.step step finish) (Lines.start s₀) ((lines.map (· ++ [10])).flatten ++ rest)).1 =
      if rest = [] then none else some ((rest.foldlM step s₀).bind finish) := by
  rw [outputs_lines step finish s₀ lines rest hlines hrest]
  obtain ⟨-, -, -, oc, op⟩ := outputs_line step finish rest (Lines.start s₀) trivial hrest
  rw [finish_eq, oc, op]
  cases rest <;> simp [pendingOf, Lines.start, current, bind, Except.bind]

theorem lines_stream {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (lines : List (List UInt8)) (rest : List UInt8)
    (hlines : ∀ l ∈ lines, 10 ∉ l) (hrest : 10 ∉ rest) :
    (FramedReader.outputs r.lines.step r.lines.start ((lines.map (· ++ [10])).flatten ++ rest)).2 =
      lines.map fun l => (l.foldlM r.step r.start).bind r.finish :=
  stream_steps r.step r.finish r.start lines rest hlines hrest

theorem lines_finish {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (lines : List (List UInt8)) (rest : List UInt8)
    (hlines : ∀ l ∈ lines, 10 ∉ l) (hrest : 10 ∉ rest) :
    r.lines.finish (FramedReader.outputs r.lines.step r.lines.start ((lines.map (· ++ [10])).flatten ++ rest)).1 =
      if rest = [] then none else some ((rest.foldlM r.step r.start).bind r.finish) :=
  finish_steps r.step r.finish r.start lines rest hlines hrest

private def unit : ByteReader.{u} PUnit.{v + 1} PUnit.{w + 1} :=
  { State := PUnit, start := ⟨⟩, step := fun _ _ => .ok ⟨⟩, finish := fun _ => .ok ⟨⟩ }

private def counting : ByteReader.{u} PUnit.{v + 1} (ULift.{w} Nat) :=
  { State := ULift Nat, start := ⟨0⟩, step := fun n _ => .ok ⟨n.down + 1⟩, finish := fun n => .ok ⟨n.down⟩ }

theorem lines_stream_rejects_silent :
    kill% lines_stream (ByteReader.lines := fun _ =>
      { State := PUnit, start := ⟨⟩, step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have := h unit [[]] [] (by simp) (by simp)
  simp [FramedReader.outputs] at this

theorem lines_stream_rejects_at_end :
    kill% lines_stream (ByteReader.lines := fun r =>
      { State := r.lines.State, start := r.lines.start, step := fun s x => ((r.lines.step s x).1, none),
        finish := r.lines.finish }) := by
  intro h
  have := h unit [[]] [] (by simp) (by simp)
  simp [FramedReader.outputs] at this

theorem lines_stream_rejects_unrestarted :
    kill% lines_stream (ByteReader.lines := fun r =>
      { State := r.State, start := r.start,
        step := fun s x => if x = 10 then (s, some (r.finish s)) else ((r.step s x).toOption.getD s, none),
        finish := fun _ => none }) := by
  intro h
  have := congrArg (List.map fun r => r.toOption.map ULift.down) (h counting [[0], [0]] [] (by decide) (by decide))
  revert this
  decide

theorem lines_finish_rejects_none :
    kill% lines_finish (ByteReader.lines := fun r =>
      { State := r.lines.State, start := r.lines.start, step := r.lines.step, finish := fun _ => none }) := by
  intro h
  have := h unit [] [0] (by simp) (by decide)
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
    ∀ (xs : List UInt8) (l : Lines σ), startOf (FramedReader.outputs (Lines.step step finish) l xs).1 = startOf l
  | [], _ => rfl
  | x :: xs, l => by
    simp only [FramedReader.outputs]
    rw [startOf_outputs step finish xs, startOf_step]

private theorem reset_steps {σ : Type u} {ε : Type v} {β : Type w} (step : σ → UInt8 → Except ε σ)
    (finish : σ → Except ε β) (s₀ : σ) (p : List UInt8) :
    (FramedReader.outputs (Lines.step step finish) (Lines.start s₀) (p ++ [10])).1 = Lines.start s₀ := by
  rw [FramedReader.outputs_append]
  simp only [FramedReader.outputs, step_ten, startOf_outputs]
  rfl

theorem lines_reset {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.lines.step r.lines.start (p ++ [10])).1 = r.lines.start :=
  reset_steps r.step r.finish r.start p

theorem lines_reset_rejects_counting :
    kill% lines_reset (ByteReader.lines := fun _ =>
      { State := ULift Nat, start := ⟨0⟩,
        step := fun n x => if x = 10 then (⟨n.down + 1⟩, none) else (n, none), finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h unit [])
  revert this
  decide

theorem lines_reset_rejects_keeping_bytes :
    kill% lines_reset (ByteReader.lines := fun _ =>
      { State := ULift (List UInt8), start := ⟨[]⟩, step := fun bs x => (⟨bs.down ++ [x]⟩, none),
        finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h unit [])
  revert this
  decide

theorem lines_reset_rejects_unrestarted :
    kill% lines_reset (ByteReader.lines := fun r =>
      { State := r.State, start := r.start,
        step := fun s x => if x = 10 then (s, some (r.finish s)) else ((r.step s x).toOption.getD s, none),
        finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h counting [0])
  revert this
  decide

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
  rw [Value.read, Reader.feed_eq, byteArray_foldlM]
  rfl

private theorem mapM_lines {ε : Type} {β : Type w} (g : List UInt8 → Except ε β) :
    ∀ (ls : List (List UInt8)) (n : Nat),
      ((ls.map g).zipIdx n).mapM (fun (o, i) => o.mapError (LinesError.line i)) =
        (ls.zipIdx n).mapM (fun (l, i) => (g l).mapError (LinesError.line i))
  | [], _ => rfl
  | l :: ls, n => by simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, mapM_lines g ls (n + 1)]

theorem ByteReader.eachLine_eq {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (f : ByteArray → Except ε β)
    (hf : ∀ l : List UInt8, (l.foldlM r.step r.start).bind r.finish = f ⟨l.toArray⟩) (b : ByteArray) :
    r.eachLine b = readEachLine f b := by
  obtain ⟨lines, rest, hb, hlines, hrest⟩ := split_lines b.data.toList
  have hout := lines_stream r lines rest hlines hrest
  have hfin := lines_finish r lines rest hlines hrest
  have hsplit := splitLines_framed lines rest hlines hrest
  rw [← hb] at hout hfin hsplit
  dsimp only [ByteReader.eachLine, readEachLine]
  rw [r.lines.feed_eq, hsplit]
  dsimp only
  rw [hout, hfin, Array.zipIdx_toArray, List.mapM_toArray, mapM_lines]
  simp only [hf]
  cases (lines.zipIdx).mapM (fun (l, i) => (f ⟨l.toArray⟩).mapError (LinesError.line i)) with
  | error e => rfl
  | ok vs => by_cases h : rest = [] <;> simp [h, Functor.map, Except.map]

theorem readLines_eq (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    Value.readLines sp maxDepth b = readEachLine (Value.read sp maxDepth) b :=
  ByteReader.eachLine_eq (Value.reader sp maxDepth) (Value.read sp maxDepth) (read_list sp maxDepth) b

theorem readLines_framing (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (vs : Array Value) :
    Value.readLines sp maxDepth b = .ok vs ↔
      ∃ lines : List ByteArray, b.data.toList = (lines.map fun l => l.data.toList ++ [10]).flatten ∧
        (∀ l ∈ lines, 10 ∉ l.data.toList) ∧ lines.mapM (Value.read sp maxDepth) = .ok vs.toList := by
  rw [readLines_eq]
  exact readEachLine_ok _ b vs

theorem readLines_eq_rejects_empty : kill% readLines_eq (Value.readLines := fun _ _ _ => .ok #[]) := by
  intro h
  cases h .canonical 0 ⟨#[1]⟩

theorem readLines_stream (sp : Spelling) (maxDepth : Nat) (b : ByteArray) (vs : Array Value)
    (hend : ∀ x ∈ b.data.toList.getLast?, x = 10) :
    Value.readLines sp maxDepth b = .ok vs ↔
      (FramedReader.outputs (Value.reader sp maxDepth).lines.step (Value.reader sp maxDepth).lines.start
        b.data.toList).2 = vs.toList.map .ok := by
  rw [readLines_framing]
  constructor
  · rintro ⟨lines, hb, hlines, hmap⟩
    have hb' : b.data.toList = ((lines.map (·.data.toList)).map (· ++ [10])).flatten ++ [] := by
      rw [hb]; simp [Function.comp_def]
    rw [hb', lines_stream (Value.reader sp maxDepth) _ [] (by simpa using hlines) (by simp)]
    rw [← (mapM_ok _ lines vs.toList).mp hmap]
    simp only [List.map_map]
    congr 1
    funext l
    exact read_list sp maxDepth _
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
    rw [hb, lines_stream (Value.reader sp maxDepth) _ [] hlines hrest] at hout
    rw [← hout]
    simp only [List.map_map]
    congr 1
    funext l
    exact (read_list sp maxDepth l).symm

theorem decode_stream {α : Type u} [FromValue α] (maxDepth : Nat) (l : List UInt8) :
    (l.foldlM (decoder (α := α) maxDepth).step (decoder maxDepth).start).bind (decoder maxDepth).finish =
      decode (α := α) maxDepth ⟨l.toArray⟩ := by
  rw [← byteArray_foldlM (b := ⟨l.toArray⟩), ← (decoder maxDepth).feed_eq]
  show ((Reader.feed (Reader.start .canonical maxDepth) ⟨l.toArray⟩).mapError DecodeError.read).bind
    (decoder maxDepth).finish = _
  rw [decode, Value.read]
  cases Reader.feed (Reader.start .canonical maxDepth) ⟨l.toArray⟩ with
  | error e => rfl
  | ok r => rfl

end ExactJSON
