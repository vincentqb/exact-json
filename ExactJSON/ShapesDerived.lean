module

public import ExactJSON.Shapes
public import ExactJSON.Derive
public import ExactJSON.Lawful
meta import ExactJSON.Derive

@[expose] public section

namespace ExactJSON.Example

deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Point
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Shape
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Envelope
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Outline
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Thread

end ExactJSON.Example
