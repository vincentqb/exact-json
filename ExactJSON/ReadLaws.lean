module

public import ExactJSON.Read
public import ExactJSON.SpecRender
public import ExactJSON.Write
public import ExactJSON.TextSound
public import ExactJSON.TextComplete
public import ExactJSON.GrammarLaws
meta import ExactJSON.Kill

public section

namespace ExactJSON

theorem Rfc8259.read?_iff_text (s : String) (v : Value) : Rfc8259.read? s = some v ↔ Rfc8259.Text s.toList v :=
  ⟨fun h => Rfc8259.text_iff_strict.mpr (Rfc8259.read_sound s v h),
    fun h => Rfc8259.read_complete s v (Rfc8259.text_iff_strict.mp h)⟩

end ExactJSON
