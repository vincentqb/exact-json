module

public import ExactJSONRPC.Serve
public import ExactJSON.Solution
meta import ExactJSON.Kill

public section

namespace ExactJSON.RPC

theorem serve_eq {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) (b : ByteArray) :
    serve handle maxDepth b = (fun r => r.map Value.render) <$> respond handle (Value.read maxDepth b) :=
  rfl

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

theorem serveLines_run {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => serve handle maxDepth ⟨l.toArray⟩ := by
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
    (fun (x : Option Value) => x.map Value.render) <$> respond handle (Value.read maxDepth ⟨l.toArray⟩)
  rw [lineRead?_refused, read_streams]

private theorem head_response (e : Except Error Value) (id : RequestId) :
    (Value.render (response id e)).toList.head? = some '{' := by
  cases e <;> simp [response, Value.tableOf, Value.render_eq_write, write, String.toList_append]

private def nothing (_ : Nat) : Id (Except Error Value) := pure (.ok .null)

theorem serve_eq_rejects_silent : kill% serve_eq (serve := fun _ _ _ => pure none) := by
  intro h
  have := @h Id _ Nat _ nothing 0 ⟨#[49]⟩
  rw [read_one] at this
  cases this

theorem serve_eq_rejects_echo : kill% serve_eq (serve := fun _ _ b => pure (String.fromUTF8? b)) := by
  intro h
  have h1 : String.fromUTF8? ⟨#[49]⟩ = some (Value.render (response .null (.error invalidRequest))) := by
    have := @h Id _ Nat _ nothing 0 ⟨#[49]⟩
    rw [read_one] at this
    exact this
  rw [show String.fromUTF8? ⟨#[49]⟩ = some "1" by decide] at h1
  have h2 := congrArg (fun o => o.bind (·.toList.head?)) h1.symm
  simp only [Option.bind_some, head_response] at h2
  exact absurd h2 (by decide)

theorem serveLines_run_rejects_silent :
    kill% serveLines_run (serveLines := fun _ _ => { State := Unit, start := (), feed := fun s _ => pure (s, #[]) }) := by
  intro h
  have := congrArg Array.size (@h Id _ _ Nat _ nothing 0 [⟨#[49, 10]⟩])
  revert this
  rw [show ((([⟨#[49, 10]⟩] : List ByteArray).flatMap (·.data.toList)).splitOn 10).dropLast = [[49]] by
    simp [List.splitOn_cons_eq_ite_modifyHead]]
  simp [LineServer.run, serve, read_one, respond, respondTo, request?, Value.get?]
