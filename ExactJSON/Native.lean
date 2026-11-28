module

public import ExactJSON.Canonical

public section

namespace ExactJSON

namespace Native

def timeBound (n : Nat) : Nat := 40 * ((n + 1) * (Nat.log2 (n + 1) + 1) ^ 2) + 50000000

def instructionBound (n : Nat) : Nat := 1000 * ((n + 1) * (Nat.log2 (n + 1) + 1)) + 100000

@[extern "exactjson_read_nanos"] opaque readNanos : @& Spelling → @& Nat → @& ByteArray → Nat

@[extern "exactjson_read_instructions"] opaque readInstructions : @& Spelling → @& Nat → @& ByteArray → Nat

@[extern "exactjson_render_instructions"] opaque renderInstructions : @& Value → Nat

@[extern "exactjson_stream_instructions"] opaque streamInstructions : @& Spelling → @& Nat → @& ByteArray → Nat

axiom read_time : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  readNanos sp maxDepth b ≤ timeBound b.size

axiom read_instructions : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  readInstructions sp maxDepth b ≤ instructionBound b.size

axiom render_instructions : ∀ (v : Value), renderInstructions v ≤ instructionBound (write v).utf8ByteSize

axiom stream_instructions : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  streamInstructions sp maxDepth b ≤ instructionBound b.size

end Native

end ExactJSON
