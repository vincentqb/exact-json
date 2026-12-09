module

public import ExactJSONRPC.Spec
meta import SoftwareChallenge

public section

namespace ExactJSON.RPC

def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m := sorry

theorem serveLines_run {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [FromValue α]
    (handle : α → m (Except Error Value)) (maxDepth : Nat) (chunks : List ByteArray) :
    (serveLines handle maxDepth).run chunks =
      (fun rs => rs.toArray) <$> ((chunks.flatMap (·.data.toList)).splitOn 10).dropLast.filterMapM
        fun l => (fun r => r.map Value.render) <$> respond handle ((Value.reader maxDepth).run ⟨l.toArray⟩) := by
  sorry

theorem serveLines_run_rejects_silent :
    kill serveLines_run (serveLines := fun _ _ => { State := Unit, start := (), feed := fun s _ => pure (s, #[]) }) := by
  sorry

end ExactJSON.RPC
