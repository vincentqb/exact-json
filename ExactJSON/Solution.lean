module

public import ExactJSON.Codec
public import ExactJSON.Printable
public import ExactJSON.Write
public import ExactJSON.CodecLaws
public import ExactJSON.Lawful
public import ExactJSON.DateTimeLaws
public import ExactJSON.FloatCodec
public import ExactJSON.ShapesCodec
public import ExactJSON.LinesLaws
public import ExactJSON.TypedLaws
public import ExactJSON.FramingLaws
public import ExactJSON.Native

public section

namespace ExactJSON

universe u

theorem render_no_control (v : Value) : ∀ c ∈ v.render.toList, mustEscape c = false :=
  printable_render v

theorem read_render_sorted (v w : Value) : Rfc8259.Text v.render.toList w ↔ v.Distinct ∧ w = v.sorted := by
  rw [← Rfc8259.read?_iff_text, spec_read_render_sorted]
  cases h : v.isDistinct <;> simp [Value.Distinct, h, eq_comm]

theorem render_composes (v : Value) : v.render = write v :=
  Value.render_eq_write v

theorem render_composes_rejects_null :
    ¬ ∀ (v : Value), (fun (_ : Value) => "null") v = write v := by
  intro h
  have := h (.boolean true)
  simp [write] at this

theorem render_no_control_rejects_newline :
    ¬ ∀ (v : Value), ∀ c ∈ ((fun (_ : Value) => "\n") v).toList, mustEscape c = false := by
  intro h
  exact absurd (h .null '\n' (by decide)) (by decide)

theorem read_render_sorted_rejects_null :
    ¬ ∀ (v w : Value), Rfc8259.Text ((fun (_ : Value) => "null") v).toList w ↔ v.Distinct ∧ w = v.sorted := by
  intro h
  have hn : Rfc8259.read? "null" = some .null := by rfl
  have := (Rfc8259.read?_iff_text _ _).mpr ((h (.boolean true) (.boolean true)).mpr ⟨rfl, rfl⟩)
  change Rfc8259.read? "null" = _ at this
  rw [hn] at this
  cases this

theorem render_no_control_applies : ∃ (v : Value), ∃ (c : Char), c ∈ v.render.toList :=
  ⟨.null, 'n', by decide +kernel⟩

theorem world_consistent :
    ∃ (readNanos : Spelling → Nat → ByteArray → Nat) (readInstructions : Spelling → Nat → ByteArray → Nat)
      (renderInstructions : Value → Nat) (streamInstructions : Spelling → Nat → ByteArray → Nat),
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray), readNanos sp maxDepth b ≤ Native.timeBound b.size) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        readInstructions sp maxDepth b ≤ Native.workBound (Native.work b)) ∧
      (∀ (v : Value), renderInstructions v ≤ Native.workBound (Native.work (write v).toUTF8)) ∧
      (∀ (sp : Spelling) (maxDepth : Nat) (b : ByteArray),
        streamInstructions sp maxDepth b ≤ Native.workBound (Native.lineWork b)) :=
  ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => Nat.zero_le _,
    fun _ _ _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end ExactJSON
