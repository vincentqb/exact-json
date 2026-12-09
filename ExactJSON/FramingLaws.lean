module

public import ExactJSON.Framing
public import ExactJSON.ReadLaws
public import ExactJSON.Codec
meta import ExactJSON.Kill

public section

namespace ExactJSON

universe u v w

theorem FramedReader.outputs_append {σ : Type u} {ο : Type v} (step : σ → UInt8 → σ × Option ο) :
    ∀ (s : σ) (a b : List UInt8), FramedReader.outputs step s (a ++ b) =
      ((FramedReader.outputs step (FramedReader.outputs step s a).1 b).1,
        (FramedReader.outputs step s a).2 ++ (FramedReader.outputs step (FramedReader.outputs step s a).1 b).2)
  | _, [], _ => by simp [FramedReader.outputs]
  | s, x :: a, b => by simp [FramedReader.outputs, FramedReader.outputs_append step (step s x).1 a b]

/-- What a framing yields on bytes cut into `parts`, from `s` at the start of the first: the state in the last part,
and what each part before it yields at its separator. -/
private def framesOf {P : Type u} {ο : Type v} (f : Frames P ο) : P → List (List UInt8) → P × List ο
  | s, [] => (s, [])
  | s, [q] => (q.foldl f.push s, [])
  | s, q :: q' :: qs =>
    ((framesOf f f.next (q' :: qs)).1, (f.cut (q.foldl f.push s)).toList ++ (framesOf f f.next (q' :: qs)).2)

private theorem outputs_prepend {P : Type u} {ο : Type v} (f : Frames P ο) :
    ∀ (xs acc : List UInt8) (s : P),
      FramedReader.outputs f.step (acc.reverse.foldl f.push s) xs =
        framesOf f s (List.splitOnPPrepend (· == f.sep) xs acc)
  | [], acc, s => by simp [FramedReader.outputs, framesOf]
  | x :: xs, acc, s => by
    by_cases hx : x = f.sep
    · rw [List.splitOnPPrepend_cons_pos (by simp [hx])]
      have ih := outputs_prepend f xs [] f.next
      simp only [List.reverse_nil, List.foldl_nil, List.splitOnPPrepend_nil_right] at ih
      obtain ⟨q', qs, hq⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil (· == f.sep) xs)
      rw [hq] at ih ⊢
      simp only [FramedReader.outputs, Frames.step, hx, ite_true, ih, framesOf]
    · rw [List.splitOnPPrepend_cons_neg (by simp [hx])]
      have ih := outputs_prepend f xs (x :: acc) s
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih
      simp only [FramedReader.outputs, Frames.step, hx, ite_false, ih, Option.toList_none, List.nil_append]

/-- A framing's steps on `xs` yield, part by part, what `framesOf` says of the parts that `xs` splits into. -/
private theorem outputs_splitOn {P : Type u} {ο : Type v} (f : Frames P ο) (s : P) (xs : List UInt8) :
    FramedReader.outputs f.step s xs = framesOf f s (xs.splitOn f.sep) := by
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend]
  exact outputs_prepend f xs [] s

private theorem outputs_reset {P : Type u} {ο : Type v} (f : Frames P ο) (s : P) (p : List UInt8) :
    (FramedReader.outputs f.step s (p ++ [f.sep])).1 = f.next := by
  rw [FramedReader.outputs_append]
  simp [FramedReader.outputs, Frames.step]

theorem ByteReader.run_mk {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (l : List UInt8) :
    r.run ⟨l.toArray⟩ = (l.foldlM r.step r.start).bind r.finish := by
  rw [ByteReader.run, byteArray_foldlM]

private theorem lines_parts {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    ∀ parts : List (List UInt8), parts ≠ [] →
      (framesOf r.lineFrames (.start r.start) parts).2 =
          parts.dropLast.map (fun l => (r.run ⟨l.toArray⟩).mapError FrameError.refused) ∧
        r.lineFrames.close (framesOf r.lineFrames (.start r.start) parts).1 =
          if parts.getLast? = some [] then none else some (.error .unended)
  | [], h => absurd rfl h
  | [q], _ => by
    refine ⟨rfl, ?_⟩
    show (q.foldl (Part.push r.step) (.start r.start)).last.map _ = _
    rw [Part.foldl_push]
    cases q with
    | nil => rfl
    | cons x q => simp [Part.start, List.getLast?_cons]
  | q :: q' :: qs, _ => by
    obtain ⟨h1, h2⟩ := lines_parts r (q' :: qs) (List.cons_ne_nil _ _)
    refine ⟨?_, h2⟩
    show (r.lineFrames.cut (q.foldl (Part.push r.step) (.start r.start))).toList ++
      (framesOf r.lineFrames (.start r.start) (q' :: qs)).2 = _
    rw [h1, Part.foldl_push, List.dropLast_cons_cons, List.map_cons, ByteReader.run_mk]
    rfl

/-- The steps of a reader of lines yield, at each line feed, the inner reader's result on the line it ends. -/
private theorem lines_splitOn {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (xs : List UInt8) :
    FramedReader.outputs r.lines.step r.lines.start xs = framesOf r.lineFrames (.start r.start) (xs.splitOn 10) :=
  outputs_splitOn r.lineFrames _ xs

/-- The steps of a reader of lines yield, at each line feed, the inner reader's result on the line it ends. -/
theorem lines_outputs {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (xs : List UInt8) :
    (FramedReader.outputs r.lines.step r.lines.start xs).2 =
      (xs.splitOn 10).dropLast.map fun l => (r.run ⟨l.toArray⟩).mapError FrameError.refused := by
  rw [lines_splitOn]
  exact (lines_parts r _ (List.splitOn_ne_nil _ _)).1

theorem lines_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.lines.run b = readEachLine r.run b := by
  obtain ⟨h1, h2⟩ := lines_parts r (b.data.toList.splitOn 10) (List.splitOn_ne_nil _ _)
  show ((FramedReader.outputs r.lines.step r.lines.start b.data.toList).2 ++
    (r.lineFrames.close (FramedReader.outputs r.lines.step r.lines.start b.data.toList).1).toList).toArray = _
  rw [lines_splitOn, h1, h2, readEachLine]
  split <;> rfl

theorem lines_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.lines.step r.lines.start (p ++ [10])).1 = r.lines.start :=
  outputs_reset r.lineFrames _ p

/-- What an element of a JSON text sequence yields, as `readEachElement` reads it with `r`: nothing when it has no
bytes. -/
private def elementOf {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (e : List UInt8) :
    Option (Except (FrameError ε) β) :=
  if e = [] then none else
    some (if e.getLast? = some 10 then (r.run ⟨e.toArray⟩).mapError FrameError.refused else .error .unended)

private theorem seq_cut {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (e : List UInt8) :
    SeqPart.cut r.finish (e.foldl (SeqPart.push r.step) (.element (.start r.start))) = elementOf r e := by
  rw [SeqPart.foldl_element, Part.foldl_push, elementOf, ByteReader.run_mk]
  rcases List.eq_nil_or_concat e with rfl | ⟨L, x, rfl⟩
  · rfl
  · rw [List.concat_eq_append, ite_eq_right (by simp), List.getLast?_concat]
    simp only [Part.start, Option.some_or, Option.some.injEq]
    rfl

private theorem seq_parts {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    ∀ parts : List (List UInt8), parts ≠ [] →
      (framesOf r.seqFrames (.element (.start r.start)) parts).2 ++
          (r.seqFrames.close (framesOf r.seqFrames (.element (.start r.start)) parts).1).toList =
        parts.filterMap (elementOf r)
  | [], h => absurd rfl h
  | [e], _ => by
    show [] ++ (SeqPart.cut r.finish (e.foldl (SeqPart.push r.step) (.element (.start r.start)))).toList = _
    rw [seq_cut, List.nil_append, List.filterMap_cons, List.filterMap_nil]
    cases elementOf r e <;> rfl
  | e :: e' :: es, _ => by
    have ih := seq_parts r (e' :: es) (List.cons_ne_nil _ _)
    show (SeqPart.cut r.finish (e.foldl (SeqPart.push r.step) (.element (.start r.start)))).toList ++
      (framesOf r.seqFrames (.element (.start r.start)) (e' :: es)).2 ++
        (r.seqFrames.close (framesOf r.seqFrames (.element (.start r.start)) (e' :: es)).1).toList = _
    rw [List.append_assoc, ih, seq_cut, List.filterMap_cons (a := e)]
    cases elementOf r e <;> rfl

private theorem filter_map {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    ∀ es : List (List UInt8), (es.filter (· ≠ [])).map (fun e => if e.getLast? = some 10 then
      (r.run ⟨e.toArray⟩).mapError FrameError.refused else .error .unended) = es.filterMap (elementOf r)
  | [] => rfl
  | e :: es => by
    have ih := filter_map r es
    by_cases h : e = [] <;> simp_all [elementOf]

theorem seq_stream {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) :
    r.seq.run b = readEachElement r.run b := by
  have hsplit : FramedReader.outputs r.seq.step r.seq.start b.data.toList =
      framesOf r.seqFrames (.before false) (b.data.toList.splitOn 30) :=
    outputs_splitOn r.seqFrames _ _
  show ((FramedReader.outputs r.seq.step r.seq.start b.data.toList).2 ++
    (r.seqFrames.close (FramedReader.outputs r.seq.step r.seq.start b.data.toList).1).toList).toArray = _
  rw [hsplit, readEachElement]
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 30 b.data.toList)
  rw [hq]
  have hbefore : SeqPart.cut r.finish (q.foldl (SeqPart.push r.step) (.before false)) =
      if q = [] then none else some (.error .unstarted) := by
    rw [SeqPart.foldl_before]
    cases q <;> rfl
  cases qs with
  | nil =>
    show ([] ++ (SeqPart.cut r.finish (q.foldl (SeqPart.push r.step) (.before false))).toList).toArray = _
    rw [hbefore]
    by_cases h : q = [] <;> simp [h]
  | cons e es =>
    show ((SeqPart.cut r.finish (q.foldl (SeqPart.push r.step) (.before false))).toList ++
      (framesOf r.seqFrames (.element (.start r.start)) (e :: es)).2 ++
        (r.seqFrames.close (framesOf r.seqFrames (.element (.start r.start)) (e :: es)).1).toList).toArray = _
    rw [List.append_assoc, seq_parts r (e :: es) (List.cons_ne_nil _ _), hbefore, ← filter_map r (e :: es)]
    by_cases h : q = [] <;> simp only [h, ite_true, ite_false] <;> rfl

theorem seq_reset {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : List UInt8) :
    (FramedReader.outputs r.seq.step r.seq.start (p ++ [30])).1 = (FramedReader.outputs r.seq.step r.seq.start [30]).1 :=
  (outputs_reset r.seqFrames _ p).trans (outputs_reset r.seqFrames _ []).symm

private def unit : ByteReader.{u} PUnit.{1} PUnit.{w + 1} :=
  { State := PUnit, start := ⟨⟩, step := fun _ _ => .ok ⟨⟩, finish := fun _ => .ok ⟨⟩ }

private def counting : ByteReader.{u} PUnit.{1} (ULift.{w} Nat) :=
  { State := ULift Nat, start := ⟨0⟩, step := fun n _ => .ok ⟨n.down + 1⟩, finish := fun n => .ok ⟨n.down⟩ }

theorem readEachLine_empty {ε : Type} {β : Type w} (f : ByteArray → Except ε β) : readEachLine f .empty = #[] := by
  show readEachLine f ⟨#[]⟩ = _
  simp [readEachLine]

theorem readEachElement_empty {ε : Type} {β : Type w} (f : ByteArray → Except ε β) :
    readEachElement f .empty = #[] := by
  show readEachElement f ⟨#[]⟩ = _
  simp [readEachElement]

private theorem eachLine_one {ε : Type} {β : Type w} (f : ByteArray → Except ε β) :
    readEachLine f ⟨#[10]⟩ = #[(f ⟨#[]⟩).mapError .refused] := by
  simp [readEachLine, List.splitOn_cons_eq_ite_modifyHead]

private theorem eachLine_two {ε : Type} {β : Type w} (f : ByteArray → Except ε β) :
    readEachLine f ⟨#[0, 10, 0, 10]⟩ = #[(f ⟨#[0]⟩).mapError .refused, (f ⟨#[0]⟩).mapError .refused] := by
  simp [readEachLine, List.splitOn_cons_eq_ite_modifyHead]

private theorem eachLine_unended {ε : Type} {β : Type w} (f : ByteArray → Except ε β) {x : UInt8} (hx : x ≠ 10) :
    readEachLine f ⟨#[x]⟩ = #[.error .unended] := by
  simp [readEachLine, List.splitOn_cons_eq_ite_modifyHead, hx]

private theorem eachElement_unstarted {ε : Type} {β : Type w} (f : ByteArray → Except ε β) {x : UInt8}
    (hx : x ≠ 30) : readEachElement f ⟨#[x]⟩ = #[.error .unstarted] := by
  simp [readEachElement, List.splitOn_cons_eq_ite_modifyHead, hx]

theorem lines_stream_rejects_silent :
    kill% lines_stream (ByteReader.lines := fun _ =>
      { State := PUnit, start := ⟨⟩, step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have := congrArg Array.size ((h unit ⟨#[10]⟩).trans (eachLine_one _))
  revert this
  decide

theorem lines_stream_rejects_at_end :
    kill% lines_stream (ByteReader.lines := fun r =>
      { State := r.lines.State, start := r.lines.start, step := fun s x => ((r.lines.step s x).1, none),
        finish := r.lines.finish }) := by
  intro h
  have := congrArg Array.size ((h unit ⟨#[10]⟩).trans (eachLine_one _))
  revert this
  decide

theorem lines_stream_rejects_unrestarted :
    kill% lines_stream (ByteReader.lines := fun r =>
      { State := r.State, start := r.start,
        step := fun s x => if x = 10 then (s, some ((r.finish s).mapError .refused))
          else ((r.step s x).toOption.getD s, none),
        finish := fun _ => none }) := by
  intro h
  have := congrArg (fun a => a.toList.map fun r => r.toOption.map ULift.down)
    ((h counting ⟨#[0, 10, 0, 10]⟩).trans (eachLine_two _))
  revert this
  decide

theorem lines_stream_rejects_silent_end :
    kill% lines_stream (ByteReader.lines := fun r =>
      { State := r.lines.State, start := r.lines.start, step := r.lines.step, finish := fun _ => none }) := by
  intro h
  have := congrArg Array.size ((h unit ⟨#[0]⟩).trans (eachLine_unended _ (by decide)))
  revert this
  decide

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
        step := fun s x => if x = 10 then (s, some ((r.finish s).mapError .refused))
          else ((r.step s x).toOption.getD s, none),
        finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h counting [0])
  revert this
  decide

theorem seq_stream_rejects_silent :
    kill% seq_stream (ByteReader.seq := fun _ =>
      { State := PUnit, start := ⟨⟩, step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have := congrArg Array.size ((h unit ⟨#[0]⟩).trans (eachElement_unstarted _ (by decide)))
  revert this
  decide

theorem seq_reset_rejects_counting :
    kill% seq_reset (ByteReader.seq := fun _ =>
      { State := ULift Nat, start := ⟨0⟩,
        step := fun n x => if x = 30 then (⟨n.down + 1⟩, none) else (n, none), finish := fun _ => none }) := by
  intro h
  have := congrArg ULift.down (h unit [30])
  revert this
  decide

theorem readLines_eq (maxDepth : Nat) (b : ByteArray) :
    Value.readLines maxDepth b = readEachLine (Value.read maxDepth) b := by
  rw [Value.readLines, FramedReader.runFeed_eq, lines_stream]
  congr
  funext b
  rw [Value.read_eq]
  rfl

theorem readSeq_eq (maxDepth : Nat) (b : ByteArray) :
    Value.readSeq maxDepth b = readEachElement (Value.read maxDepth) b := by
  rw [Value.readSeq, FramedReader.runFeed_eq, seq_stream]
  congr
  funext b
  rw [Value.read_eq]
  rfl

theorem readLines_eq_rejects_empty : kill% readLines_eq (Value.readLines := fun _ _ => #[]) := by
  intro h
  have := congrArg Array.size ((h 0 ⟨#[1]⟩).trans (eachLine_unended _ (by decide)))
  revert this
  decide

theorem readSeq_eq_rejects_empty : kill% readSeq_eq (Value.readSeq := fun _ _ => #[]) := by
  intro h
  have := congrArg Array.size ((h 0 ⟨#[0]⟩).trans (eachElement_unstarted _ (by decide)))
  revert this
  decide

theorem decode_stream {α : Type u} [FromValue α] (maxDepth : Nat) (b : ByteArray) :
    decode (α := α) maxDepth b = (decoder maxDepth).run b := by
  show _ = ((b.foldlM (fun r x => (Reader.step r x).mapError DecodeError.read) (Reader.start maxDepth)).bind
    fun r => decodeRead (Reader.finish r))
  rw [byteArray_foldlM, foldlM_mapError, decode, Value.read_eq, byteArray_foldlM]
  cases b.data.toList.foldlM Reader.step (Reader.start maxDepth) with
  | error e => rfl
  | ok r => rfl

end ExactJSON
