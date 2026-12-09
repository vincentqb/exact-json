module

public import ExactJSONRPC.Spec
meta import SoftwareChallenge

public section

namespace ExactJSON.RPC

def serve {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) (b : ByteArray) : m (Option String) := sorry

def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m := sorry

theorem serve_eq {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) (b : ByteArray) :
    serve handle maxDepth b = (fun r => r.map Value.render) <$> respond handle (Value.read maxDepth b) := by
  sorry

theorem serveLines_run {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => serve handle maxDepth ⟨l.toArray⟩ := by
  sorry

theorem serve_eq_rejects_silent : kill serve_eq (serve := fun _ _ _ => pure none) := by
  sorry

theorem serve_eq_rejects_echo : kill serve_eq (serve := fun _ _ b => pure (String.fromUTF8? b)) := by
  sorry

theorem serveLines_run_rejects_silent :
    kill serveLines_run (serveLines := fun _ _ => { State := Unit, start := (), feed := fun s _ => pure (s, #[]) }) := by
  sorry

end ExactJSON.RPC
