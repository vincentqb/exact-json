module

public import ExactJSONRPC.Spec
public import ExactJSON.Framing

@[expose] public section

namespace ExactJSON.RPC

/-- Serves the bytes of one message or batch: the canonical text of the response to what they read as, if any. -/
def serve {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) (b : ByteArray) : m (Option String) :=
  (fun r => r.map Value.render) <$> respond handle (Value.read maxDepth b)

/-- What a line reads as, as `respond` takes it: its value, or why `Value.reader` refuses it. The line reader yields
nothing else at a line feed. -/
def lineRead? : Except (FrameError ReadError) Value → Option (Except ReadError Value)
  | .ok v => some (.ok v)
  | .error (.refused e) => some (.error e)
  | .error _ => none

/-- Serves JSON Lines as their bytes arrive: the line reader of `Value.reader` gives each whole line's message,
and each is served in turn. -/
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
