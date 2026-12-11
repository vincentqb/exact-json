module

public import Solution.ExactJSON.StreamLaws
public import ExactJSON.Codec

public section

namespace ExactJSON

universe u w

/-- The reader of an `α` from a reader of values reads what `fromValue?` reads the value as, and says whether
reading the bytes or reading their value failed. -/
theorem ByteReader.decode_run {α : Type w} [FromValue α] (r : ByteReader.{u} ReadError Value) (b : ByteArray) :
    (r.decode : ByteReader DecodeError α).run b = match r.run b with
      | .error e => .error (.read e)
      | .ok v => (fromValue? v).mapError .value := by
  show ((r.feed r.start b).mapError DecodeError.read).bind _ = _
  rw [ByteReader.run]
  cases r.feed r.start b <;> rfl

/-- The reader of an `α` reads back what the writer writes: the text of the value of an `a` within the bound reads
as `a`. -/
theorem decode_render {α : Type u} [ToValue α] [FromValue α] [LawfulValue α] {maxDepth : Nat} (a : α)
    (h : (toValue a).depth ≤ maxDepth) : (Value.reader maxDepth).decode.run (toValue a).render.toUTF8 = .ok a := by
  rw [ByteReader.decode_run, read_render h]
  show (fromValue? (toValue a)).mapError DecodeError.value = .ok a
  rw [LawfulValue.fromValue_toValue]
  rfl

end ExactJSON
