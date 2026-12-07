module

public import ExactJSON.Shapes
public import ExactJSON.Derive
public import ExactJSON.Lawful
meta import ExactJSON.Derive

@[expose] public section

namespace ExactJSON.Example

derive_json Point, Shape, Envelope, Outline, Thread

end ExactJSON.Example
