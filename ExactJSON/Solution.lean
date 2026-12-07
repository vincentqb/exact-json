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
meta import ExactJSON.Kill

public section

namespace ExactJSON

universe u

theorem render_no_control (v : Value) : ∀ c ∈ v.render.toList, mustEscape c = false :=
  printable_render v

theorem read_render_sorted (v w : Value) :
    (∃ a b c t, v.render.toList = a ++ b ++ c ∧ Rfc8259.Ws a ∧ Rfc8259.Node b t ∧ Rfc8259.Ws c ∧ Rfc8259.Faithful t w) ↔
      v.Distinct ∧ w = v.sorted := by
  have text : (∃ a b c t, v.render.toList = a ++ b ++ c ∧ Rfc8259.Ws a ∧ Rfc8259.Node b t ∧ Rfc8259.Ws c ∧
      Rfc8259.Faithful t w) ↔ Rfc8259.Text v.render.toList w :=
    ⟨fun ⟨a, b, c, t, h, ha, hb, hc, hf⟩ => ⟨t, ⟨a, b, c, h, ha, hb, hc⟩, hf⟩,
      fun ⟨t, ⟨a, b, c, h, ha, hb, hc⟩, hf⟩ => ⟨a, b, c, t, h, ha, hb, hc, hf⟩⟩
  rw [text, ← Rfc8259.read?_iff_text, spec_read_render_sorted]
  cases h : v.isDistinct <;> simp [Value.Distinct, h, eq_comm]

theorem render_composes (v : Value) : v.render = write v :=
  Value.render_eq_write v

theorem render_composes_rejects_null : kill% render_composes (Value.render := fun _ => "null") := by
  intro h
  have := h (.boolean true)
  simp [write] at this

theorem render_no_control_rejects_newline : kill% render_no_control (Value.render := fun _ => "\n") := by
  intro h
  exact absurd (h .null '\n' (by decide)) (by decide)

theorem read_render_sorted_rejects_null : kill% read_render_sorted (Value.render := fun _ => "null") := by
  intro h
  obtain ⟨a, b, c, t, he, ha, hb, hc, hf⟩ := (h (.boolean true) (.boolean true)).mpr ⟨rfl, rfl⟩
  have hn : Rfc8259.read? "null" = some .null := by rfl
  have := (Rfc8259.read?_iff_text "null" (.boolean true)).mpr ⟨t, ⟨a, b, c, he, ha, hb, hc⟩, hf⟩
  rw [hn] at this
  cases this

theorem render_no_control_applies : witness% render_no_control :=
  ⟨.null, 'n', by decide +kernel⟩

end ExactJSON
