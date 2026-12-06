module

public import ExactJSON.Shapes
public import ExactJSON.Derive
public import ExactJSON.Lawful
meta import ExactJSON.Derive

@[expose] public section

namespace ExactJSON.Example

derive_json Point, Shape, Envelope, Outline, Thread
derive_json (internal "kind") Event
derive_json (adjacent "method" "params") Call
derive_json (untagged) Ref, Outcome

end ExactJSON.Example
