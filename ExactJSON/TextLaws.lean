module

public import ExactJSON.TextSound
public import ExactJSON.TextComplete
public import ExactJSON.GrammarLaws

public section

namespace ExactJSON

theorem Rfc8259.read?_iff_text (s : String) (v : Value) : Rfc8259.read? s = some v ↔ Rfc8259.Text s.toList v :=
  ⟨fun h => Rfc8259.text_iff_strict.mpr (Rfc8259.read_sound s v h),
    fun h => Rfc8259.read_complete s v (Rfc8259.text_iff_strict.mp h)⟩

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp only [String.fromUTF8?, String.toUTF8_eq_toByteArray, dite_eq_left s.isValidUTF8]
  rfl

theorem holds_writeWith {number : Decimal → String} (hnum : Spells number) (v : Value) :
    Holds (writeWith number v).toUTF8 v :=
  ⟨writeWith number v, fromUTF8?_toUTF8 _, (Rfc8259.read?_iff_text _ _).mp (read?_writeWith hnum v)⟩

theorem holds_write (v : Value) : Holds (write v).toUTF8 v := holds_writeWith Decimal.text_spells v

end ExactJSON
