module

public import ExactJSON.RPC.Spec
public import Solution.ExactJSON.Framing

@[expose] public section

namespace ExactJSON.RPC

def lineRead? : Except (FrameError ReadError) Value → Option (Except ReadError Value)
  | .ok v => some (.ok v)
  | .error (.refused e) => some (.error e)
  | .error _ => none

def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m where
  State := (Value.reader maxDepth).lines.State
  start := (Value.reader maxDepth).lines.start
  feed s c :=
    let r := (Value.reader maxDepth).lines.feed s c
    (fun rs => (r.1, rs.toArray)) <$> r.2.toList.filterMapM fun o =>
      match lineRead? o with
      | some x => (fun x => x.map Value.render) <$> respond handle x
      | none => pure none

end ExactJSON.RPC

end
