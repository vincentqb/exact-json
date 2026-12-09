module

public import ExactJSON.Read

@[expose] public section

namespace ExactJSON

universe u v w

/-- How a framed reader cuts bytes into parts at a separator byte, and reads each part: the state of the first part
and of each later part at its start, a byte of a part, a run of a part's bytes with no separator in it, at once,
and what a part yields when its separator comes and when the bytes end in it. -/
structure Frames (P : Type u) (ο : Type v) where
  sep : UInt8
  first : P
  next : P
  push : P → UInt8 → P
  pushRun : P → ByteArray → P
  pushRun_eq : ∀ p b, pushRun p b = b.data.toList.foldl push p
  cut : P → Option ο
  close : P → Option ο

/-- A byte: at the separator, the part ends with what it yields, and the next part starts; any other byte goes to
the part. -/
@[inline] def Frames.step {P : Type u} {ο : Type v} (f : Frames P ο) (p : P) (x : UInt8) : P × Option ο :=
  if x = f.sep then (f.next, f.cut p) else (f.push p x, none)

end ExactJSON

end

public section

namespace ExactJSON

universe u v

variable {P : Type u} {ο : Type v}

private def sepEnd (sep : UInt8) (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] = sep then i else sepEnd sep b (i + 1)) else i
termination_by b.size - i

@[specialize] private def feedLoop (f : Frames P ο) (b : ByteArray) (i : Nat) (p : P) (acc : Array ο) :
    P × Array ο :=
  if i < b.size then
    let j := sepEnd f.sep b i
    let p' := f.pushRun p (b.extract i j)
    if hj : i ≤ j ∧ j < b.size then feedLoop f b (j + 1) f.next ((f.cut p').elim acc acc.push)
    else (p', acc)
  else (p, acc)
termination_by b.size - i

/-- The steps on all of `b`, a run of bytes between separators at a time. -/
def Frames.feed (f : Frames P ο) (p : P) (b : ByteArray) : P × Array ο :=
  feedLoop f b 0 p #[]

private theorem drop_cons {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

private theorem sepEnd_spec (sep : UInt8) (b : ByteArray) (i : Nat) :
    i ≤ sepEnd sep b i ∧ sepEnd sep b i ≤ max i b.size ∧ sep ∉ (b.data.toList.drop i).take (sepEnd sep b i - i) ∧
      (sepEnd sep b i < b.size → b.data.toList.drop (sepEnd sep b i) = sep :: b.data.toList.drop (sepEnd sep b i + 1)) := by
  fun_induction sepEnd sep b i with
  | case1 i h hb =>
    refine ⟨Nat.le_refl i, by omega, by simp, fun _ => ?_⟩
    rw [drop_cons h, hb]
  | case2 i h hb ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by omega, by omega, ?_, h4⟩
    rw [drop_cons h, show sepEnd sep b (i + 1) - i = (sepEnd sep b (i + 1) - (i + 1)) + 1 by omega, List.take_succ_cons]
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hb he.symm
    · exact h3 hm
  | case3 i h => exact ⟨Nat.le_refl i, by omega, by simp, fun h' => absurd h' h⟩

private theorem extract_toList (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp [ByteArray.extract, ByteArray.copySlice, Array.toList_extract, List.extract]

private abbrev fstep (f : Frames P ο) : P × Array ο → UInt8 → P × Array ο := fun acc x =>
  let r := f.step acc.1 x
  (r.1, r.2.elim acc.2 acc.2.push)

private theorem fold_quiet (f : Frames P ο) :
    ∀ (xs : List UInt8) (p : P) (acc : Array ο), f.sep ∉ xs →
      xs.foldl (fstep f) (p, acc) = (xs.foldl f.push p, acc)
  | [], _, _, _ => rfl
  | x :: xs, p, acc, hx => by
    have hx0 : x ≠ f.sep := fun h => hx (h ▸ List.mem_cons_self ..)
    rw [List.foldl_cons, List.foldl_cons]
    simp only [fstep, Frames.step, hx0, ite_false, Option.elim_none]
    exact fold_quiet f xs _ acc fun h => hx (List.mem_cons_of_mem _ h)

private theorem feedLoop_eq (f : Frames P ο) (b : ByteArray) (i : Nat) (p : P) (acc : Array ο) :
    feedLoop f b i p acc = (b.data.toList.drop i).foldl (fstep f) (p, acc) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  fun_induction feedLoop f b i p acc with
  | case1 i p acc h j p' hj ih =>
    rw [ih]
    obtain ⟨h1, h2, h3, h4⟩ := sepEnd_spec f.sep b i
    have hd : b.data.toList.drop i =
        (b.data.toList.drop i).take (sepEnd f.sep b i - i) ++ b.data.toList.drop (sepEnd f.sep b i) := by
      have := List.take_append_drop (sepEnd f.sep b i - i) (b.data.toList.drop i)
      rw [List.drop_drop, show i + (sepEnd f.sep b i - i) = sepEnd f.sep b i by omega] at this
      exact this.symm
    rw [hd, List.foldl_append, h4 hj.2, List.foldl_cons, fold_quiet f _ p acc h3, ← extract_toList,
      ← f.pushRun_eq]
    simp [fstep, Frames.step, j, p']
  | case2 i p acc h j p' hj =>
    obtain ⟨h1, h2, h3, h4⟩ := sepEnd_spec f.sep b i
    have hje : sepEnd f.sep b i = b.size := by omega
    have ht : (b.data.toList.drop i).take (sepEnd f.sep b i - i) = b.data.toList.drop i := by
      apply List.take_of_length_le
      simp only [List.length_drop]
      omega
    have h3' : f.sep ∉ b.data.toList.drop i := by rw [← ht]; exact h3
    rw [fold_quiet f _ p acc h3', ← ht, ← extract_toList, ← f.pushRun_eq]
  | case3 i p acc h =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

private theorem fold_outputs (f : Frames P ο) :
    ∀ (xs : List UInt8) (p : P) (acc : Array ο),
      xs.foldl (fstep f) (p, acc) =
        ((FramedReader.outputs f.step p xs).1, acc ++ (FramedReader.outputs f.step p xs).2.toArray)
  | [], p, acc => by simp [FramedReader.outputs]
  | x :: xs, p, acc => by
    rw [List.foldl_cons]
    simp only [fstep]
    rw [fold_outputs f xs]
    cases h : (f.step p x).2 <;> simp [FramedReader.outputs, h]

theorem Frames.feed_eq (f : Frames P ο) (p : P) (b : ByteArray) :
    f.feed p b = let r := FramedReader.outputs f.step p b.data.toList; (r.1, r.2.toArray) := by
  unfold Frames.feed
  rw [feedLoop_eq, List.drop_zero, fold_outputs]
  simp

end ExactJSON

end

@[expose] public section

namespace ExactJSON

universe u v w

/-- A framed reader that cuts its bytes as `f` does. -/
@[inline] def Frames.reader {P : Type u} {ε : Type v} {β : Type w} (f : Frames P (Except ε β)) :
    FramedReader.{u} ε β where
  State := P
  start := f.first
  step := f.step
  feed := f.feed
  finish := f.close
  feed_eq := f.feed_eq

/-- A part of a framed text read so far: the state of a reader after its bytes, or why it refused them, and the
part's last byte, if any. -/
structure Part (ε : Type) (σ : Type u) where
  state : Except ε σ
  last : Option UInt8

/-- A part with no bytes yet. -/
@[inline] def Part.start {ε : Type} {σ : Type u} (s : σ) : Part ε σ := ⟨.ok s, none⟩

/-- A part with one more byte, which the reader steps on. -/
@[inline] def Part.push {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (p : Part ε σ) (x : UInt8) :
    Part ε σ :=
  ⟨p.state.bind (step · x), some x⟩

/-- A part with a run of more bytes, which the reader takes at once. -/
@[inline] def Part.pushRun {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : Part ε r.State) (b : ByteArray) :
    Part ε r.State :=
  ⟨p.state.bind (r.fold · b), if h : 0 < b.size then some b[b.size - 1] else p.last⟩

theorem Part.foldl_push {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) :
    ∀ (xs : List UInt8) (p : Part ε σ),
      xs.foldl (Part.push step) p = ⟨p.state.bind (xs.foldlM step ·), xs.getLast?.or p.last⟩
  | [], ⟨s, l⟩ => by cases s <;> rfl
  | x :: xs, ⟨s, l⟩ => by
    rw [List.foldl_cons, Part.foldl_push step xs]
    simp only [Part.push, Part.mk.injEq]
    constructor
    · cases s <;> rfl
    · cases xs <;> simp [List.getLast?_cons]

theorem Part.pushRun_eq {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : Part ε r.State) (b : ByteArray) :
    Part.pushRun r p b = b.data.toList.foldl (Part.push r.step) p := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  rw [Part.foldl_push, Part.pushRun]
  congr 1
  · congr 1
    funext s
    rw [ByteReader.fold_eq, byteArray_foldlM]
  · rw [List.getLast?_eq_getElem?]
    split
    · next h =>
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [Option.some_or, ← hsize]
      rfl
    · next h =>
      rw [List.getElem?_eq_none (by omega)]
      rfl

/-- How JSON Lines frame texts for `r`: each line is a part, ended by a line feed, and yields `r`'s result on its
bytes; the bytes after the last line feed, if any, yield that they have none (`unended`). -/
@[inline] def ByteReader.lineFrames {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    Frames (Part ε r.State) (Except (FrameError ε) β) where
  sep := 10
  first := .start r.start
  next := .start r.start
  push := Part.push r.step
  pushRun := Part.pushRun r
  pushRun_eq := Part.pushRun_eq r
  cut p := some ((p.state.bind r.finish).mapError .refused)
  close p := p.last.map fun _ => .error .unended

/-- Reads JSON Lines by `r` as their bytes arrive: at each line feed, `r`'s result on the line it ends; at the end,
that the bytes after the last line feed, if any, have none. After each line feed it is back at its start. -/
@[inline] def ByteReader.lines {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) : FramedReader.{u} (FrameError ε) β :=
  r.lineFrames.reader

/-- A part of a JSON text sequence read so far: the bytes before its first record separator, of which it keeps
whether there are any; or an element, as the state of a reader after its bytes, or why it refused them, but for a
line feed at their end, which it holds back (`ended`) until the next byte shows whether the line feed ends the
element. -/
inductive SeqPart (ε : Type) (σ : Type u) where
  | before (any : Bool)
  | element (state : Except ε σ) (ended : Bool)

/-- An element's state with the line feed that it holds back, if any, given to the reader. -/
@[inline] def SeqPart.release {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ)
    (ended : Bool) : Except ε σ :=
  if ended then s.bind (step · 10) else s

/-- A part of a JSON text sequence with one more byte: an element holds a line feed back, and gives any other byte
to the reader after the line feed it holds back, if any. -/
@[inline] def SeqPart.push {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) : SeqPart ε σ → UInt8 → SeqPart ε σ
  | .before _, _ => .before true
  | .element s ended, x =>
    if x = 10 then .element (SeqPart.release step s ended) true
    else .element ((SeqPart.release step s ended).bind (step · x)) false

/-- A part of a JSON text sequence with a run of more bytes: an element gives them to the reader at once, but for a
line feed at the run's end, which it holds back. -/
@[inline] def SeqPart.pushRun {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    SeqPart ε r.State → ByteArray → SeqPart ε r.State
  | .before any, b => .before (any || b.size != 0)
  | .element s ended, b =>
    if h : 0 < b.size then
      if b[b.size - 1] = 10 then
        .element ((SeqPart.release r.step s ended).bind (r.fold · (b.extract 0 (b.size - 1)))) true
      else .element ((SeqPart.release r.step s ended).bind (r.fold · b)) false
    else .element s ended

/-- The element after the bytes `e` from the state `s`: the reader's state after them, but for a line feed at their
end, which it holds back. -/
def SeqPart.after {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ) (e : List UInt8) :
    SeqPart ε σ :=
  .element (s.bind ((if e.getLast? = some 10 then e.dropLast else e).foldlM step ·)) (e.getLast? = some 10)

theorem SeqPart.element_after {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ)
    (ended : Bool) : SeqPart.element s ended = SeqPart.after step s (if ended then [10] else []) := by
  cases ended <;> cases s <;> rfl

private theorem release_after {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ)
    (e : List UInt8) :
    SeqPart.release step (s.bind ((if e.getLast? = some 10 then e.dropLast else e).foldlM step ·))
      (e.getLast? = some 10) = s.bind (e.foldlM step ·) := by
  by_cases h : e.getLast? = some 10
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simp only [SeqPart.release, h, decide_true, ite_true, List.dropLast_concat, List.foldlM_append,
      List.foldlM_cons, List.foldlM_nil, bind_pure]
    cases s <;> rfl
  · simp [SeqPart.release, h]

private theorem push_after {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ)
    (e : List UInt8) (x : UInt8) :
    SeqPart.push step (SeqPart.after step s e) x = SeqPart.after step s (e ++ [x]) := by
  rw [SeqPart.after, SeqPart.push, release_after]
  by_cases hx : x = 10
  · simp [SeqPart.after, hx]
  · simp only [hx, ite_false, SeqPart.after, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq, decide_false, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    cases s <;> rfl

theorem SeqPart.foldl_after {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ) :
    ∀ (xs e : List UInt8), xs.foldl (SeqPart.push step) (SeqPart.after step s e) = SeqPart.after step s (e ++ xs)
  | [], e => by simp
  | x :: xs, e => by
    rw [List.foldl_cons, push_after, SeqPart.foldl_after step s xs, List.append_assoc, List.singleton_append]

theorem SeqPart.foldl_before {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) :
    ∀ (xs : List UInt8) (any : Bool), xs.foldl (SeqPart.push step) (.before any) = .before (any || !xs.isEmpty)
  | [], any => by simp
  | x :: xs, any => by simp [SeqPart.push, SeqPart.foldl_before step xs]

private theorem release_append {ε : Type} {σ : Type u} (step : σ → UInt8 → Except ε σ) (s : Except ε σ)
    (ended : Bool) (xs : List UInt8) :
    s.bind (((if ended then [10] else []) ++ xs).foldlM step ·) =
      (SeqPart.release step s ended).bind (xs.foldlM step ·) := by
  cases ended <;> cases s <;> rfl

private theorem pushRun_element {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (s : Except ε r.State)
    (ended : Bool) (b : ByteArray) :
    SeqPart.pushRun r (.element s ended) b =
      SeqPart.after r.step s ((if ended then [10] else []) ++ b.data.toList) := by
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  have hfold : ∀ (c : ByteArray) (t : r.State), r.fold t c = c.data.toList.foldlM r.step t := fun c t => by
    rw [ByteReader.fold_eq, byteArray_foldlM]
  rw [SeqPart.pushRun]
  split
  · next h =>
    have hne : b.data.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : ((if ended then [10] else []) ++ b.data.toList).getLast? = some b[b.size - 1] := by
      rw [List.getLast?_append, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_or]
      simp only [← hsize]
      rfl
    rw [SeqPart.after, hlast]
    split
    · next hx =>
      rw [ite_eq_left (by rw [hx]), List.dropLast_append_of_ne_nil hne, release_append]
      congr 1
      · congr 1
        funext t
        rw [hfold, extract_toList, List.drop_zero, Nat.sub_zero, List.dropLast_eq_take, ← hsize]
      · simp [hx]
    · next hx =>
      rw [ite_eq_right (by simpa using hx), release_append]
      congr 1
      · congr 1
        funext t
        rw [hfold]
      · simp [hx]
  · next h =>
    have hnil : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.append_nil, ← SeqPart.element_after]

theorem SeqPart.pushRun_eq {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) (p : SeqPart ε r.State) (b : ByteArray) :
    SeqPart.pushRun r p b = b.data.toList.foldl (SeqPart.push r.step) p := by
  cases p with
  | before any =>
    rw [SeqPart.foldl_before, SeqPart.pushRun]
    have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
    cases h : b.data.toList <;> simp_all
  | element s ended =>
    rw [pushRun_element, SeqPart.element_after r.step s ended, SeqPart.foldl_after]

/-- What a part of a JSON text sequence yields when it ends: for bytes before the first record separator, that
they come before it (`unstarted`); for an element, `finish`'s result on it when a line feed that it holds back ends
it, and else that it has none (`unended`). -/
def SeqPart.cut {ε : Type} {σ : Type u} {β : Type w} (finish : σ → Except ε β) :
    SeqPart ε σ → Option (Except (FrameError ε) β)
  | .before any => if any then some (.error .unstarted) else none
  | .element s ended => some (if ended then (s.bind finish).mapError .refused else .error .unended)

/-- How a JSON text sequence (RFC 7464) frames texts for `r`: each element is a part, from a record separator
(0x1E) up to the next one, and the bytes before the first separator are a part too. -/
@[inline] def ByteReader.seqFrames {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) :
    Frames (SeqPart ε r.State) (Except (FrameError ε) β) where
  sep := 30
  first := .before false
  next := .element (.ok r.start) false
  push := SeqPart.push r.step
  pushRun := SeqPart.pushRun r
  pushRun_eq := SeqPart.pushRun_eq r
  cut := SeqPart.cut r.finish
  close := SeqPart.cut r.finish

/-- Reads a JSON text sequence by `r` as its bytes arrive: at each record separator, what the part it ends yields;
at the end, what the last part yields. After each record separator it is where it was after the first. -/
@[inline] def ByteReader.seq {ε : Type} {β : Type w} (r : ByteReader.{u} ε β) : FramedReader.{u} (FrameError ε) β :=
  r.seqFrames.reader

/-- What the reader yields from all of `b`, fed at once: its run (`FramedReader.runFeed_eq`). -/
def FramedReader.runFeed {ε : Type v} {β : Type w} (r : FramedReader.{u} ε β) (b : ByteArray) : Array (Except ε β) :=
  let fed := r.feed r.start b
  (r.finish fed.1).elim fed.2 fed.2.push

theorem FramedReader.runFeed_eq {ε : Type v} {β : Type w} (r : FramedReader.{u} ε β) (b : ByteArray) :
    r.runFeed b = r.run b := by
  rw [FramedReader.runFeed, FramedReader.run, r.feed_eq]
  cases r.finish (FramedReader.outputs r.step r.start b.data.toList).1 <;> simp

/-- Reads JSON Lines: for each line, ended by a line feed, the value of its JSON text or why it has none; and that
the bytes after the last line feed, if any, have none. -/
def Value.readLines (maxDepth : Nat) (b : ByteArray) : Array (Except (FrameError ReadError) Value) :=
  (Value.reader maxDepth).lines.runFeed b

/-- Reads a JSON text sequence: for each element, after a record separator, the value of its JSON text or why it
has none; and whether bytes come before the first record separator. -/
def Value.readSeq (maxDepth : Nat) (b : ByteArray) : Array (Except (FrameError ReadError) Value) :=
  (Value.reader maxDepth).seq.runFeed b

end ExactJSON

end
