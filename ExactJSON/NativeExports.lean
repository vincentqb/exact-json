module

public import ExactJSON.Render
public import ExactJSON.Framing

public section

namespace ExactJSON

namespace NativeExports

@[export exactjson_value_render]
def render (v : Value) : String := v.render

@[export exactjson_read_stream]
def readStream (sp : Spelling) (maxDepth : Nat) (b : ByteArray) :
    (Lines Reader × Array (Except ReadError Value)) × Option (Except ReadError Value) :=
  let r := Lines.feed Reader.step Reader.finish (Value.readStream sp maxDepth) b
  (r, Lines.finish Reader.step Reader.finish r.1)

end NativeExports

end ExactJSON
