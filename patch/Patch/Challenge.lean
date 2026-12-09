module

public import ExactJSONPatch.Spec
meta import SoftwareChallenge

public section

namespace ExactJSON

def Pointer.parse? : String → Option Pointer := sorry

instance instFromValueOperation : FromValue Operation := sorry

def Value.diff : Value → Value → Array Operation := sorry

theorem pointer_parse (s : String) (p : Pointer) : Pointer.parse? s = some p ↔ p.text = s := by
  sorry

theorem lawful_operation :
    (∀ (a : Operation) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := Operation) w = toValue a) ∧
      (∀ a : Operation, FromValue.view (α := Operation) (toValue a) = toValue a) ∧
      (∀ w : Value, (FromValue.view (α := Operation) w).Part w) ∧
      (∀ (b : Operation) (w : Value),
          (toValue b).Part w ↔ (toValue b).Part (FromValue.view (α := Operation) w)) := by
  sorry

theorem view_operation (w : Value) : FromValue.view (α := Operation) w = Operation.view w := by
  sorry

theorem diff_patch (a b : Value) : a.patch (a.diff b) = some b := by
  sorry

theorem diff_self (a : Value) : a.diff a = #[] := by
  sorry

theorem diff_eq (a b : Value) : a.diff b = a.diffSpec b := by
  sorry

theorem diff_local (a b x y : Value) (p : Pointer) (hx : a.at? p = some x) (hb : a.replace? p y = some b) :
    a.diff b = (x.diff y).map (·.under p) := by
  sorry

theorem pointer_parse_rejects_none : kill pointer_parse (Pointer.parse? := fun _ => none) := by
  sorry

theorem lawful_operation_rejects_failure :
    kill lawful_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem view_operation_rejects_whole : kill view_operation (instFromValueOperation := ⟨fun _ => .error "", id⟩) := by
  sorry

theorem diff_patch_rejects_empty : kill diff_patch (Value.diff := fun _ _ => #[]) := by
  sorry

theorem diff_self_rejects_root : kill diff_self (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := by
  sorry

theorem diff_eq_rejects_root : kill diff_eq (Value.diff := fun _ b => #[.replace ⟨[]⟩ b]) := by
  sorry

theorem diff_local_rejects_root :
    kill diff_local (Value.diff := fun a b => if a = b then #[] else #[.replace ⟨[]⟩ b]) := by
  sorry

end ExactJSON
