module

public import ExactJSONCLI.Spec
public import ExactJSON.FramingLaws
public import ExactJSON.StreamLaws
meta import ExactJSON.Kill

@[expose] public section

namespace ExactJSON.CLI

/-- What `exactjson` writes for the value of a line, or of the one text: its canonical text and a line feed. -/
@[inline] def asLine (o : Except (FrameError ReadError) Value) : Except (FrameError ReadError) String :=
  o.map fun v => v.render ++ "\n"

/-- What `exactjson` writes for the value of an element of a JSON text sequence: a record separator, its canonical
text and a line feed. -/
@[inline] def asElement (o : Except (FrameError ReadError) Value) : Except (FrameError ReadError) String :=
  o.map fun v => "\x1e" ++ v.render ++ "\n"

/-- Where `normalizer` is in its input, with the state of what reads it there. -/
inductive Reading where
  /-- Before the first byte. -/
  | start
  /-- In the first line, which does not start with a record separator: `Value.reader`'s state after its bytes so
  far. -/
  | first (s : (Value.reader maxDepth).State)
  /-- In one JSON text, as the first line does not read as a value: `Value.reader`'s state after the bytes so far,
  or why it refuses them. -/
  | text (s : Except ReadError (Value.reader maxDepth).State)
  /-- In JSON Lines, after the first line, which reads as a value: the state of `Value.reader`'s line reader. -/
  | lines (s : (Value.reader maxDepth).lines.State)
  /-- In a JSON text sequence, as the first byte is a record separator: the state of `Value.reader`'s reader of
  sequences. -/
  | seq (s : (Value.reader maxDepth).seq.State)

/-- A byte of the first line. At the line feed that ends it, the line's text, and JSON Lines from there on, when the
line reads as a value; otherwise one JSON text, the line feed in it. Any other byte goes to the line. -/
@[inline] def stepFirst (s : (Value.reader maxDepth).State) (x : UInt8) :
    Reading × Option (Except (FrameError ReadError) String) :=
  if x = 10 then
    match (Value.reader maxDepth).finish s with
    | .ok v => (.lines (Value.reader maxDepth).lines.start, some (.ok (v.render ++ "\n")))
    | .error _ => (.text ((Value.reader maxDepth).step s 10), none)
  else
    match (Value.reader maxDepth).step s x with
    | .ok s => (.first s, none)
    | .error e => (.text (.error e), none)

/-- A byte of JSON Lines, by the line reader. -/
@[inline] def stepLines (s : (Value.reader maxDepth).lines.State) (x : UInt8) :
    Reading × Option (Except (FrameError ReadError) String) :=
  let r := (Value.reader maxDepth).lines.step s x
  (.lines r.1, r.2.map asLine)

/-- A byte of a JSON text sequence, by the reader of sequences. -/
@[inline] def stepSeq (s : (Value.reader maxDepth).seq.State) (x : UInt8) :
    Reading × Option (Except (FrameError ReadError) String) :=
  let r := (Value.reader maxDepth).seq.step s x
  (.seq r.1, r.2.map asElement)

/-- A byte of the input: the first byte starts a JSON text sequence when it is a record separator, and the first
line otherwise. -/
def step : Reading → UInt8 → Reading × Option (Except (FrameError ReadError) String)
  | .start, x => if x = 30 then stepSeq (Value.reader maxDepth).seq.start x else stepFirst (Value.reader maxDepth).start x
  | .first s, x => stepFirst s x
  | .text s, x => (.text (s.bind ((Value.reader maxDepth).step · x)), none)
  | .lines s, x => stepLines s x
  | .seq s, x => stepSeq s x

/-- The index of the first line feed in `b` at `i` or after it, or the size of `b` when there is none. -/
def lineEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (if b[i] = 10 then i else lineEnd b (i + 1)) else i
termination_by b.size - i

/-- `lineEnd` by `USize` indices, which the compiled code steps without boxing them: `n` is the size of `b`. -/
def lineEndAt (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) : USize :=
  if h : i < n then (if b.uget i (hn ▸ h) = 10 then i else lineEndAt b n hn (i + 1)) else i
termination_by n.toNat - i.toNat
decreasing_by
  have hi : i.toNat < n.toNat := h
  have hs := n.toNat_lt_size
  have : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  omega

/-- The index of the first line feed in `b`, or the size of `b` when there is none; by `USize` indices when
`USize` counts the bytes of `b`, as it does every array in memory. -/
@[inline] def firstLineFeed (b : ByteArray) : Nat :=
  if h : b.size < USize.size then
    (lineEndAt b b.usize (by rw [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat', ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt h]) 0).toNat
  else lineEnd b 0

/-- Bytes of JSON Lines, at once, by the line reader. -/
@[inline] def feedLines (s : (Value.reader maxDepth).lines.State) (b : ByteArray) :
    Reading × Array (Except (FrameError ReadError) String) :=
  let r := (Value.reader maxDepth).lines.feed s b
  (.lines r.1, r.2.map asLine)

/-- Bytes of a JSON text sequence, at once, by the reader of sequences. -/
@[inline] def feedSeq (s : (Value.reader maxDepth).seq.State) (b : ByteArray) :
    Reading × Array (Except (FrameError ReadError) String) :=
  let r := (Value.reader maxDepth).seq.feed s b
  (.seq r.1, r.2.map asElement)

/-- Bytes of one JSON text, at once, by `Value.reader`. -/
@[inline] def feedText (s : Except ReadError (Value.reader maxDepth).State) (b : ByteArray) :
    Reading × Array (Except (FrameError ReadError) String) :=
  (.text (s.bind ((Value.reader maxDepth).feed · b)), #[])

/-- Bytes of the first line and on, at once: those before the first line feed by `Value.reader`; at the line feed,
what `stepFirst` does; and the bytes after it by the reader of what that starts. -/
def feedFirst (s : (Value.reader maxDepth).State) (b : ByteArray) :
    Reading × Array (Except (FrameError ReadError) String) :=
  let j := firstLineFeed b
  if j < b.size then
    match (Value.reader maxDepth).feed s (b.extract 0 j) with
    | .error e => (.text (.error e), #[])
    | .ok s =>
      match (Value.reader maxDepth).finish s with
      | .ok v =>
        let r := feedLines (Value.reader maxDepth).lines.start (b.extract (j + 1) b.size)
        (r.1, #[.ok (v.render ++ "\n")] ++ r.2)
      | .error _ => feedText ((Value.reader maxDepth).step s 10) (b.extract (j + 1) b.size)
  else
    match (Value.reader maxDepth).feed s b with
    | .ok s => (.first s, #[])
    | .error e => (.text (.error e), #[])

/-- The first bytes of the input, at once, when they do not start with a record separator: what `feedFirst` does
from `Value.reader`'s start, but when they hold the first line feed, all of them are read again from the start, by
the line reader when the first line reads as a value, and as one JSON text otherwise, rather than the bytes after
the line feed alone. -/
def feedStart (b : ByteArray) : Reading × Array (Except (FrameError ReadError) String) :=
  if firstLineFeed b < b.size then
    match (Value.reader maxDepth).run (b.extract 0 (firstLineFeed b)) with
    | .ok _ => feedLines (Value.reader maxDepth).lines.start b
    | .error _ => feedText (.ok (Value.reader maxDepth).start) b
  else feedFirst (Value.reader maxDepth).start b

/-- Bytes of the input, at once, as `step` takes them one at a time. -/
def feed : Reading → ByteArray → Reading × Array (Except (FrameError ReadError) String)
  | .start, b =>
    if h : 0 < b.size then
      if b[0] = 30 then feedSeq (Value.reader maxDepth).seq.start b else feedStart b
    else (.start, #[])
  | .first s, b => feedFirst s b
  | .text s, b => feedText s b
  | .lines s, b => feedLines s b
  | .seq s, b => feedSeq s b

/-- What the end of the input yields: nothing when there are no bytes; the one text's value, or why it has none; or
what the end of the last line or element yields, if anything. -/
def finish : Reading → Option (Except (FrameError ReadError) String)
  | .start => none
  | .first s => some (asLine (((Value.reader maxDepth).finish s).mapError .refused))
  | .text s => some (asLine ((s.bind (Value.reader maxDepth).finish).mapError .refused))
  | .lines s => ((Value.reader maxDepth).lines.finish s).map asLine
  | .seq s => ((Value.reader maxDepth).seq.finish s).map asElement

end ExactJSON.CLI

end

public section

namespace ExactJSON.CLI

/-! ### Feeding a chunk is stepping on its bytes -/

private theorem outputs_map {σ τ ο π : Type} (f : σ → UInt8 → σ × Option ο) (g : τ → UInt8 → τ × Option π)
    (w : σ → τ) (m : ο → π) (h : ∀ s x, g (w s) x = (w (f s x).1, (f s x).2.map m)) :
    ∀ (xs : List UInt8) (s : σ), FramedReader.outputs g (w s) xs =
      (w (FramedReader.outputs f s xs).1, (FramedReader.outputs f s xs).2.map m)
  | [], _ => rfl
  | x :: xs, s => by
    simp only [FramedReader.outputs, h, outputs_map f g w m h xs]
    cases (f s x).2 <;> simp

private theorem outputs_lines (s : (Value.reader maxDepth).lines.State) (xs : List UInt8) :
    FramedReader.outputs step (.lines s) xs =
      (.lines (FramedReader.outputs (Value.reader maxDepth).lines.step s xs).1,
        (FramedReader.outputs (Value.reader maxDepth).lines.step s xs).2.map asLine) :=
  outputs_map _ step Reading.lines asLine (fun _ _ => rfl) xs s

private theorem outputs_seq (s : (Value.reader maxDepth).seq.State) (xs : List UInt8) :
    FramedReader.outputs step (.seq s) xs =
      (.seq (FramedReader.outputs (Value.reader maxDepth).seq.step s xs).1,
        (FramedReader.outputs (Value.reader maxDepth).seq.step s xs).2.map asElement) :=
  outputs_map _ step Reading.seq asElement (fun _ _ => rfl) xs s

private theorem outputs_text : ∀ (xs : List UInt8) (s : Except ReadError (Value.reader maxDepth).State),
    FramedReader.outputs step (.text s) xs = (.text (s.bind (xs.foldlM (Value.reader maxDepth).step ·)), [])
  | [], s => by cases s <;> rfl
  | x :: xs, s => by
    simp only [FramedReader.outputs, step, outputs_text xs, Option.toList_none, List.nil_append]
    cases s <;> rfl

/-- What the bytes of the first line leave, but for its line feed: the first line read on, or one JSON text that
`Value.reader` refuses. -/
private def firstAfter : Except ReadError (Value.reader maxDepth).State → Reading
  | .ok s => .first s
  | .error e => .text (.error e)

private theorem outputs_first : ∀ (xs : List UInt8) (s : (Value.reader maxDepth).State), (10 : UInt8) ∉ xs →
    FramedReader.outputs step (.first s) xs = (firstAfter (xs.foldlM (Value.reader maxDepth).step s), [])
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : x ≠ 10 := fun e => h (e ▸ List.mem_cons_self ..)
    have hxs : (10 : UInt8) ∉ xs := fun e => h (List.mem_cons_of_mem _ e)
    simp only [FramedReader.outputs, step, stepFirst, hx, ite_false, List.foldlM_cons]
    cases hs : (Value.reader maxDepth).step s x with
    | ok s' =>
      simp only [outputs_first xs s' hxs]
      rfl
    | error e =>
      simp only [outputs_text]
      rfl

private theorem outputs_first_line (s : (Value.reader maxDepth).State) (pre rest : List UInt8)
    (h : (10 : UInt8) ∉ pre) :
    FramedReader.outputs step (.first s) (pre ++ 10 :: rest) =
      match pre.foldlM (Value.reader maxDepth).step s with
      | .error e => (.text (.error e), [])
      | .ok s' =>
        match (Value.reader maxDepth).finish s' with
        | .ok v =>
          ((FramedReader.outputs step (.lines (Value.reader maxDepth).lines.start) rest).1,
            .ok (v.render ++ "\n") :: (FramedReader.outputs step (.lines (Value.reader maxDepth).lines.start) rest).2)
        | .error _ => FramedReader.outputs step (.text ((Value.reader maxDepth).step s' 10)) rest := by
  rw [FramedReader.outputs_append, outputs_first pre s h]
  cases pre.foldlM (Value.reader maxDepth).step s with
  | error e =>
    simp only [firstAfter, outputs_text, List.nil_append]
    rfl
  | ok s' =>
    simp only [firstAfter, FramedReader.outputs, step, stepFirst, ite_true, List.nil_append]
    cases (Value.reader maxDepth).finish s' <;> rfl

private theorem lineEnd_spec (b : ByteArray) (i : Nat) :
    i ≤ lineEnd b i ∧ lineEnd b i ≤ max i b.size ∧ (10 : UInt8) ∉ (b.data.toList.drop i).take (lineEnd b i - i) ∧
      (lineEnd b i < b.size → b.data.toList.drop (lineEnd b i) = 10 :: b.data.toList.drop (lineEnd b i + 1)) := by
  have drop_cons : ∀ {k : Nat} (h : k < b.size), b.data.toList.drop k = b[k] :: b.data.toList.drop (k + 1) :=
    fun h => by rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl
  fun_induction lineEnd b i with
  | case1 i h hb =>
    refine ⟨Nat.le_refl i, by omega, by simp, fun _ => ?_⟩
    rw [drop_cons h, hb]
  | case2 i h hb ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by omega, by omega, ?_, h4⟩
    rw [drop_cons h, show lineEnd b (i + 1) - i = (lineEnd b (i + 1) - (i + 1)) + 1 by omega, List.take_succ_cons]
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hb he.symm
    · exact h3 hm
  | case3 i h => exact ⟨Nat.le_refl i, by omega, by simp, fun h' => absurd h' h⟩

private theorem lineEndAt_eq (b : ByteArray) (n : USize) (hn : n.toNat = b.size) (i : USize) :
    (lineEndAt b n hn i).toNat = lineEnd b i.toNat := by
  fun_induction lineEndAt b n hn i with
  | case1 i h hx =>
    have hi : i.toNat < b.size := hn ▸ h
    rw [lineEnd, dite_eq_left hi, ite_eq_left (by rw [← hx]; rfl)]
  | case2 i h hx ih =>
    have hi : i.toNat < b.size := hn ▸ h
    have hs := n.toNat_lt_size
    have h1 : (i + 1).toNat = i.toNat + 1 := by
      have : i.toNat < n.toNat := h
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
    rw [ih, h1, lineEnd.eq_1 b i.toNat, dite_eq_left hi, ite_eq_right (fun e => hx (by rw [← e]; rfl))]
  | case3 i h =>
    have hi : ¬ i.toNat < b.size := fun h' => h (by rw [USize.lt_iff_toNat_lt, hn]; exact h')
    rw [lineEnd, dite_eq_right hi]

private theorem firstLineFeed_eq (b : ByteArray) : firstLineFeed b = lineEnd b 0 := by
  unfold firstLineFeed
  split
  · rw [lineEndAt_eq]
    rfl
  · rfl

private theorem extract_toList (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp [ByteArray.extract, ByteArray.copySlice, Array.toList_extract, List.extract]

/-- The bytes of `b` at its first line feed, if any: those before it, and those after it. -/
private theorem lineEnd_split (b : ByteArray) (h : lineEnd b 0 < b.size) :
    b.data.toList = (b.extract 0 (lineEnd b 0)).data.toList ++ 10 :: (b.extract (lineEnd b 0 + 1) b.size).data.toList ∧
      (10 : UInt8) ∉ (b.extract 0 (lineEnd b 0)).data.toList := by
  obtain ⟨-, -, h3, h4⟩ := lineEnd_spec b 0
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  rw [extract_toList, extract_toList, List.drop_zero, Nat.sub_zero] at *
  refine ⟨?_, h3⟩
  rw [List.take_of_length_le (l := b.data.toList.drop (lineEnd b 0 + 1)) (by simp), ← h4 h,
    List.take_append_drop]

private theorem lineEnd_none (b : ByteArray) (h : ¬ lineEnd b 0 < b.size) : (10 : UInt8) ∉ b.data.toList := by
  obtain ⟨-, h2, h3, -⟩ := lineEnd_spec b 0
  have hsize : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by omega)] at h3
  exact h3

private theorem feedFirst_eq (s : (Value.reader maxDepth).State) (b : ByteArray) :
    feedFirst s b = let r := FramedReader.outputs step (.first s) b.data.toList; (r.1, r.2.toArray) := by
  unfold feedFirst
  rw [firstLineFeed_eq]
  dsimp only
  by_cases h : lineEnd b 0 < b.size
  · rw [ite_eq_left h]
    obtain ⟨hb, hpre⟩ := lineEnd_split b h
    rw [hb, outputs_first_line s _ _ hpre, (Value.reader maxDepth).feed_eq]
    cases (b.extract 0 (lineEnd b 0)).data.toList.foldlM (Value.reader maxDepth).step s with
    | error e => rfl
    | ok s' =>
      dsimp only
      cases (Value.reader maxDepth).finish s' with
      | ok v =>
        simp only [feedLines, (Value.reader maxDepth).lines.feed_eq, outputs_lines, List.map_toArray]
        simp
      | error _ =>
        simp only [feedText, (Value.reader maxDepth).feed_eq, outputs_text]
  · rw [ite_eq_right h, outputs_first _ s (lineEnd_none b h), (Value.reader maxDepth).feed_eq]
    cases b.data.toList.foldlM (Value.reader maxDepth).step s <;> rfl

/-- The line reader on a line, its line feed, and bytes after it: the line's result at the line feed, then what it
yields on the bytes after from its start. -/
private theorem lines_line (pre rest : List UInt8) (h : (10 : UInt8) ∉ pre) :
    FramedReader.outputs (Value.reader maxDepth).lines.step (Value.reader maxDepth).lines.start (pre ++ 10 :: rest) =
      ((FramedReader.outputs (Value.reader maxDepth).lines.step (Value.reader maxDepth).lines.start rest).1,
        ((Value.reader maxDepth).run ⟨pre.toArray⟩).mapError .refused ::
          (FramedReader.outputs (Value.reader maxDepth).lines.step (Value.reader maxDepth).lines.start rest).2) := by
  rw [show pre ++ 10 :: rest = (pre ++ [10]) ++ rest by simp, FramedReader.outputs_append, lines_reset,
    lines_outputs, List.splitOn_append_cons_self_of_not_mem h]
  simp

private theorem feedStart_eq (b : ByteArray) : feedStart b = feedFirst (Value.reader maxDepth).start b := by
  unfold feedStart
  rw [firstLineFeed_eq]
  by_cases h : lineEnd b 0 < b.size
  · rw [ite_eq_left h]
    obtain ⟨hb, hpre⟩ := lineEnd_split b h
    unfold feedFirst
    rw [firstLineFeed_eq]
    dsimp only
    rw [ite_eq_left h, ByteReader.run]
    cases hf : (Value.reader maxDepth).feed (Value.reader maxDepth).start (b.extract 0 (lineEnd b 0)) with
    | error e =>
      simp only [Except.bind, feedText, (Value.reader maxDepth).feed_eq]
      rw [(Value.reader maxDepth).feed_eq] at hf
      rw [hb, List.foldlM_append, hf]
      rfl
    | ok s =>
      cases hv : (Value.reader maxDepth).finish s with
      | ok v =>
        have hrun : (Value.reader maxDepth).run ⟨(b.extract 0 (lineEnd b 0)).data.toList.toArray⟩ = .ok v := by
          rw [Array.toArray_toList, ByteReader.run, hf]
          exact hv
        simp only [Except.bind, hv, feedLines, (Value.reader maxDepth).lines.feed_eq]
        rw [hb, lines_line _ _ hpre, hrun]
        simp [asLine]
        rfl
      | error e =>
        simp only [Except.bind, hv, feedText, (Value.reader maxDepth).feed_eq]
        rw [(Value.reader maxDepth).feed_eq] at hf
        rw [hb, List.foldlM_append, hf]
        rfl
  · rw [ite_eq_right h]

private theorem outputs_start_seq (xs : List UInt8) :
    FramedReader.outputs step .start (30 :: xs) =
      FramedReader.outputs step (.seq (Value.reader maxDepth).seq.start) (30 :: xs) := by
  simp only [FramedReader.outputs, step, ite_true]

private theorem outputs_start_first {x : UInt8} (hx : x ≠ 30) (xs : List UInt8) :
    FramedReader.outputs step .start (x :: xs) =
      FramedReader.outputs step (.first (Value.reader maxDepth).start) (x :: xs) := by
  simp only [FramedReader.outputs, step, hx, ite_false]

theorem feed_eq (s : Reading) (b : ByteArray) :
    feed s b = let r := FramedReader.outputs step s b.data.toList; (r.1, r.2.toArray) := by
  cases s with
  | start =>
    by_cases h : 0 < b.size
    · have hb : b.data.toList = b[0] :: b.data.toList.drop 1 := by
        have h' := List.drop_eq_getElem_cons (l := b.data.toList) (i := 0) (by simpa using h)
        rw [List.drop_zero] at h'
        exact h'
      by_cases h0 : b[0] = 30
      · rw [show feed .start b = feedSeq (Value.reader maxDepth).seq.start b by
          simp only [feed, dite_eq_left h, ite_eq_left h0]]
        rw [hb, h0, outputs_start_seq, ← h0, ← hb]
        simp only [feedSeq, (Value.reader maxDepth).seq.feed_eq, outputs_seq, List.map_toArray]
      · rw [show feed .start b = feedStart b by simp only [feed, dite_eq_left h, ite_eq_right h0]]
        rw [feedStart_eq, hb, outputs_start_first h0, ← hb, feedFirst_eq]
    · have hb : b.data.toList = [] := List.eq_nil_of_length_eq_zero (by simp at h ⊢; omega)
      rw [show feed .start b = (.start, #[]) by simp only [feed, dite_eq_right h], hb]
      rfl
  | first s => exact feedFirst_eq s b
  | text s =>
    simp only [feed, feedText, (Value.reader maxDepth).feed_eq, outputs_text]
  | lines s =>
    simp only [feed, feedLines, (Value.reader maxDepth).lines.feed_eq, outputs_lines, List.map_toArray]
  | seq s =>
    simp only [feed, feedSeq, (Value.reader maxDepth).seq.feed_eq, outputs_seq, List.map_toArray]

end ExactJSON.CLI

end

@[expose] public section

namespace ExactJSON.CLI

/-- What `exactjson` writes for its input as it arrives: `Value.reader`'s steps on the first line, then, by what the
first byte and the first line show, the line reader of `Value.reader`, its reader of sequences, or `Value.reader`
itself on the one text, each output as `exactjson` writes it. -/
def normalizer : FramedReader.{0} (FrameError ReadError) String where
  State := Reading
  start := .start
  step := step
  feed := feed
  finish := finish
  feed_eq := feed_eq

end ExactJSON.CLI

end

public section

namespace ExactJSON.CLI

/-! ### What `normalizer` yields is what `exactjson` writes -/

private theorem size_eq (b : ByteArray) : b.size = b.data.toList.length := (Array.length_toList (xs := b.data)).symm

private theorem head_eq (b : ByteArray) : b.data[0]? = b.data.toList.head? := by
  rw [List.head?_eq_getElem?, Array.getElem?_toList]

private theorem run_bytes (b : ByteArray) :
    (Value.reader maxDepth).run b =
      (b.data.toList.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start).bind
        (Value.reader maxDepth).finish := by
  rw [ByteReader.run, (Value.reader maxDepth).feed_eq]

private theorem first_sep : ∀ l : List UInt8, (10 : UInt8) ∈ l → ∃ pre rest, l = pre ++ 10 :: rest ∧ (10 : UInt8) ∉ pre
  | [], h => absurd h (by simp)
  | x :: l, h => by
    by_cases hx : x = 10
    · exact ⟨[], l, by rw [hx]; rfl, by simp⟩
    · obtain ⟨pre, rest, hl, hpre⟩ := first_sep l ((List.mem_cons.mp h).resolve_left (Ne.symm hx))
      exact ⟨x :: pre, rest, by rw [hl]; rfl, fun hm => (List.mem_cons.mp hm).elim (fun e => hx e.symm) hpre⟩

/-- The lines of `pre`, a line feed, then `rest`: the line `pre`, then the lines of `rest`. -/
private theorem readEachLine_line {β : Type} (f : ByteArray → Except ReadError β) (b : ByteArray)
    (pre rest : List UInt8) (hb : b.data.toList = pre ++ 10 :: rest) (h : (10 : UInt8) ∉ pre) :
    readEachLine f b = #[(f ⟨pre.toArray⟩).mapError .refused] ++ readEachLine f ⟨rest.toArray⟩ := by
  unfold readEachLine
  rw [hb, List.splitOn_append_cons_self_of_not_mem h, List.toList_toArray]
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 10 rest)
  rw [hq]
  simp [List.dropLast_cons_cons, List.getLast?_cons_cons]

private theorem framing_seq (b : ByteArray) (rest : List UInt8) (hb : b.data.toList = 30 :: rest) :
    framing b = .seq := by
  unfold framing
  rw [ite_eq_right (by rw [size_eq, hb]; simp), ite_eq_left (by rw [head_eq, hb]; rfl)]

private theorem framing_text (b : ByteArray) (x : UInt8) (rest : List UInt8) (hb : b.data.toList = x :: rest)
    (hx : x ≠ 30) (hlf : (10 : UInt8) ∉ b.data.toList) : framing b = .text := by
  unfold framing
  rw [ite_eq_right (by rw [size_eq, hb]; simp), ite_eq_right (by rw [head_eq, hb]; simpa using hx),
    List.splitOn_eq_singleton hlf]

private theorem framing_line (b : ByteArray) (x : UInt8) (pre rest : List UInt8) (hx : x ≠ 30)
    (hb : b.data.toList = pre ++ 10 :: rest) (hhead : b.data.toList.head? = some x) (hpre : (10 : UInt8) ∉ pre) :
    framing b = if ((Value.reader maxDepth).run ⟨pre.toArray⟩).isOk then .lines else .text := by
  unfold framing
  rw [ite_eq_right (by rw [size_eq, hb]; simp), ite_eq_right (by rw [head_eq, hhead]; simpa using hx), hb,
    List.splitOn_append_cons_self_of_not_mem hpre]
  obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 10 rest)
  rw [hq]

private theorem output_lines (b : ByteArray) (h : framing b = .lines) :
    output b = (readEachLine (Value.reader maxDepth).run b).map asLine := by
  unfold output
  rw [h]
  rfl

private theorem output_seq (b : ByteArray) (h : framing b = .seq) :
    output b = (readEachElement (Value.reader maxDepth).run b).map asElement := by
  unfold output
  rw [h]
  rfl

private theorem output_text (b : ByteArray) (h : framing b = .text) :
    output b = #[asLine (((Value.reader maxDepth).run b).mapError .refused)] := by
  unfold output
  rw [h]
  rfl

private theorem finish_firstAfter (e : Except ReadError (Value.reader maxDepth).State) :
    finish (firstAfter e) = some (asLine ((e.bind (Value.reader maxDepth).finish).mapError .refused)) := by
  cases e <;> rfl

theorem normalizer_run (b : ByteArray) : normalizer.run b = output b := by
  rw [FramedReader.run_eq]
  show ((FramedReader.outputs step .start b.data.toList).2 ++
    (finish (FramedReader.outputs step .start b.data.toList).1).toList).toArray = output b
  cases hb : b.data.toList with
  | nil =>
    rw [output_lines b (by unfold framing; rw [ite_eq_left (by rw [size_eq, hb]; rfl)])]
    unfold readEachLine
    rw [hb]
    simp [List.splitOn_nil, FramedReader.outputs, finish]
  | cons x rest =>
    by_cases hx : x = 30
    · subst hx
      rw [output_seq b (framing_seq b rest hb), ← seq_stream, FramedReader.run_eq, hb, outputs_start_seq,
        outputs_seq]
      simp [finish, Option.toList_map]
    · rw [outputs_start_first hx]
      by_cases hlf : (10 : UInt8) ∈ x :: rest
      · obtain ⟨pre, rest', hsplit, hpre⟩ := first_sep _ hlf
        have hline := framing_line b x pre rest' hx (hb.trans hsplit) (by rw [hb]; rfl) hpre
        have hpre_run : (Value.reader maxDepth).run ⟨pre.toArray⟩ =
            (pre.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start).bind
              (Value.reader maxDepth).finish := by
          rw [run_bytes, List.toList_toArray]
        have hrun := run_bytes b
        rw [hb, hsplit, List.foldlM_append] at hrun
        rw [hsplit, outputs_first_line _ _ _ hpre]
        cases hf : pre.foldlM (Value.reader maxDepth).step (Value.reader maxDepth).start with
        | error e =>
          rw [hf] at hpre_run hrun
          rw [output_text b (by rw [hline, hpre_run]; rfl), hrun]
          rfl
        | ok s' =>
          rw [hf] at hpre_run hrun
          replace hpre_run : _ = (Value.reader maxDepth).finish s' := hpre_run
          dsimp only
          cases hv : (Value.reader maxDepth).finish s' with
          | ok v =>
            rw [hv] at hpre_run
            dsimp only
            rw [output_lines b (by rw [hline, hpre_run]; rfl),
              readEachLine_line _ b pre rest' (hb.trans hsplit) hpre, hpre_run, ← lines_stream,
              FramedReader.run_eq, List.toList_toArray, outputs_lines]
            simp [finish, asLine, Option.toList_map]
            rfl
          | error e =>
            rw [hv] at hpre_run
            dsimp only
            rw [output_text b (by rw [hline, hpre_run]; rfl), hrun, outputs_text]
            rfl
      · rw [outputs_first _ _ hlf, finish_firstAfter,
          output_text b (framing_text b x rest hb hx (by rw [hb]; exact hlf)), run_bytes, hb]
        rfl

/-! ### Kills -/

theorem normalizer_run_rejects_silent :
    kill% normalizer_run (normalizer :=
      { State := Unit, start := (), step := fun s _ => (s, none), finish := fun _ => none }) := by
  intro h
  have h1 := congrArg Array.size (h ⟨#[49]⟩)
  rw [output_text _ (framing_text _ 49 [] rfl (by decide) (by decide))] at h1
  exact absurd h1 (by decide)

theorem normalizer_run_rejects_lines :
    kill% normalizer_run (normalizer :=
      { State := (Value.reader maxDepth).lines.State, start := (Value.reader maxDepth).lines.start,
        step := fun s x =>
          let r := (Value.reader maxDepth).lines.step s x
          (r.1, r.2.map (·.map fun v => v.render ++ "\n")),
        finish := fun s => ((Value.reader maxDepth).lines.finish s).map (·.map fun v => v.render ++ "\n") }) := by
  intro h
  have h1 := h ⟨#[49]⟩
  rw [output_text _ (framing_text _ 49 [] rfl (by decide) (by decide)), read_one] at h1
  have h2 := congrArg (fun a => a[0]?.map Except.isOk) h1
  exact absurd h2 (by decide)

end ExactJSON.CLI

end
