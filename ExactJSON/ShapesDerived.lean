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

attribute [exactjson_internal "kind"] Event
attribute [exactjson_adjacent "method" "params"] Call
attribute [exactjson_untagged] Ref
attribute [exactjson_untagged] Outcome

deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Event
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Call
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Ref
deriving instance ExactJSON.ToValue, ExactJSON.FromValue, ExactJSON.LawfulValue for Outcome

end ExactJSON.Example
