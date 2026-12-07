module

public import ExactJSONRPC.Spec
public import ExactJSON.Framing

@[expose] public section

namespace ExactJSON.RPC

/-- Serves the bytes of one message or batch: the canonical text of the response to what they read as, if any. -/
def serve {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) (b : ByteArray) : m (Option String) :=
  (fun r => r.map Value.render) <$> respond handle (Value.read maxDepth b)

/-- Serves JSON Lines as their bytes arrive: the line reader of `Value.reader` gives each whole line's message,
and each is served in turn. -/
def serveLines {m : Type → Type} [Monad m] {α : Type} [FromValue α] (handle : α → m (Except Error Value))
    (maxDepth : Nat) : LineServer m where
  State := (Value.reader maxDepth).lines.State
  start := (Value.reader maxDepth).lines.start
  feed s c :=
    let r := (Value.reader maxDepth).lines.feed s c
    (fun rs => (r.1, rs.toArray)) <$> r.2.toList.filterMapM fun o => (fun x => x.map Value.render) <$> respond handle o

end ExactJSON.RPC

end
