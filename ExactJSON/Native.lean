module

public import ExactJSON.Value

public section

namespace ExactJSON

namespace Native

def timeBound (n : Nat) : Nat := 40 * ((n + 1) * (Nat.log2 (n + 1) + 1) ^ 2) + 50000000

@[extern "exactjson_read_nanos"] opaque readNanos : @& Spelling → @& Nat → @& ByteArray → Nat

axiom read_time : ∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
  readNanos sp maxDepth b ≤ timeBound b.size

end Native

end ExactJSON
