module

public import ExactJSON.RPC.Spec
public import ExactJSON.Derive
public import ExactJSON.Lawful
meta import ExactJSON.Derive

@[expose] public section

namespace ExactJSON.RPC.Demo

inductive Method where
  | subtract (minuend subtrahend : Int)
  | sum (values : List Int)
  | update (values : List Int)
  | notify_hello (value : Int)
  | get_data

derive_json Method

def handle : Method → Id (Except Error Value)
  | .subtract a b => pure (.ok (.integer (a - b)))
  | .sum xs => pure (.ok (.integer xs.sum))
  | .update _ => pure (.ok .null)
  | .notify_hello _ => pure (.ok .null)
  | .get_data => pure (.ok (.array #[.string "hello", .integer 5]))

end ExactJSON.RPC.Demo
