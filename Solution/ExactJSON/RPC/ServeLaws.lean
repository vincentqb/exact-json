module

public import Solution.ExactJSON.RPC.Serve
public import Solution.ExactJSON.StreamLaws
public import Solution.ExactJSON.Write
public import Solution.ExactJSON.FramingLaws
public import Solution.ExactJSON.ReadSpecLaws

public section

namespace ExactJSON.RPC

private theorem filterMapM_append {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → m (Option β)) :
    ∀ l₁ l₂ : List α, (l₁ ++ l₂).filterMapM f = do
      let a ← l₁.filterMapM f
      let b ← l₂.filterMapM f
      pure (a ++ b)
  | [], l₂ => by simp
  | x :: l, l₂ => by
    simp only [List.cons_append, List.filterMapM_cons, filterMapM_append f l l₂, bind_assoc]
    congr
    funext o
    cases o <;> simp

private theorem filterMapM_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} (f : β → m (Option γ))
    (g : α → β) : ∀ l : List α, (l.map g).filterMapM f = l.filterMapM (f ∘ g)
  | [] => rfl
  | x :: l => by simp [filterMapM_map f g l]

/-- Feeding chunks to a server that serves each output of a framed reader gives its responses to the outputs on
all their bytes, from any state. -/
private theorem run_framed {m : Type → Type} [Monad m] [LawfulMonad m] {ε β : Type} (r : FramedReader.{0} ε β)
    (g : Except ε β → m (Option String)) :
    ∀ (chunks : List ByteArray) (s : r.State) (acc : Array String),
      chunks.foldlM (fun (acc : r.State × Array String) c =>
          (fun a => ((FramedReader.outputs r.step acc.1 c.data.toList).1, acc.2 ++ a.toArray)) <$>
            (FramedReader.outputs r.step acc.1 c.data.toList).2.filterMapM g) (s, acc) =
        (fun rs => ((FramedReader.outputs r.step s (chunks.flatMap (·.data.toList))).1, acc ++ rs.toArray)) <$>
          (FramedReader.outputs r.step s (chunks.flatMap (·.data.toList))).2.filterMapM g
  | [], s, acc => by simp [FramedReader.outputs]
  | c :: cs, s, acc => by
    simp only [List.foldlM_cons, bind_map_left, run_framed r g cs, List.flatMap_cons, FramedReader.outputs_append,
      filterMapM_append, map_bind, Functor.map_map, bind_pure_comp]
    simp [Array.append_assoc]

private theorem lineRead?_refused (o : Except ReadError Value) : lineRead? (o.mapError FrameError.refused) = some o := by
  cases o <;> rfl

private theorem serveLines_run_reader {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => (fun r => r.map Value.render) <$> respond handle ((Value.reader maxDepth).run ⟨l.toArray⟩) := by
  show (·.2) <$> chunks.foldlM (fun (acc : (Value.reader maxDepth).lines.State × Array String) c =>
      (fun x => (x.1, acc.2 ++ x.2)) <$> ((fun rs => (((Value.reader maxDepth).lines.feed acc.1 c).1, rs.toArray)) <$>
        ((Value.reader maxDepth).lines.feed acc.1 c).2.toList.filterMapM
          fun o => match lineRead? o with
            | some x => (fun (x : Option Value) => x.map Value.render) <$> respond handle x
            | none => pure none))
      ((Value.reader maxDepth).lines.start, #[]) = _
  simp only [(Value.reader maxDepth).lines.feed_eq, List.toList_toArray, Functor.map_map]
  rw [run_framed, lines_outputs, filterMapM_map]
  simp only [Functor.map_map, Array.empty_append]
  congr 2
  funext l
  show (match lineRead? (((Value.reader maxDepth).run ⟨l.toArray⟩).mapError FrameError.refused) with
      | some x => (fun (x : Option Value) => x.map Value.render) <$> respond handle x
      | none => pure none) =
    (fun (x : Option Value) => x.map Value.render) <$> respond handle ((Value.reader maxDepth).run ⟨l.toArray⟩)
  rw [lineRead?_refused]

/-- The server answers each line that its chunks end, in turn, with the text of `respond`'s response to what the line
reads as, if any. -/
theorem serveLines_run {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => (fun r => r.map write) <$> respond handle (readSpec maxDepth ⟨l.toArray⟩) := by
  rw [serveLines_run_reader, show (Value.reader maxDepth).run = readSpec maxDepth from funext (reader_run maxDepth),
    show Value.render = write from funext Value.render_eq_write]

end ExactJSON.RPC
