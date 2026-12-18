module

public import ExactJSON.ReadSpec
public import ExactJSON.CLI.Spec
public import ExactJSON.RPC.Spec

@[expose] public section

namespace ExactJSON

universe u w

def unitReader : ByteReader.{u} PUnit.{1} PUnit.{w + 1} :=
  { State := PUnit, start := ⟨⟩, step := fun _ _ => .ok ⟨⟩, finish := fun _ => .ok ⟨⟩ }

theorem eachLine_one {ε : Type} {β : Type w} (f : ByteArray → Except ε β) :
    readEachLine f ⟨#[10]⟩ = #[(f ⟨#[]⟩).mapError .refused] := by
  simp [readEachLine, List.splitOn_cons_eq_ite_modifyHead]

theorem eachElement_unstarted {ε : Type} {β : Type w} (f : ByteArray → Except ε β) {x : UInt8} (hx : x ≠ 30) :
    readEachElement f ⟨#[x]⟩ = #[.error .unstarted] := by
  simp [readEachElement, List.splitOn_cons_eq_ite_modifyHead, hx]

theorem CLI.output_one (read : ByteArray → Except ReadError Value) (render : Value → String) :
    (CLI.output read render ⟨#[49]⟩).size = 1 := by
  have h : CLI.framing read ⟨#[49]⟩ = .text := by
    unfold CLI.framing
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
      show (⟨#[49]⟩ : ByteArray).data.toList.splitOn 10 = [[49]] by simp [List.splitOn_cons_eq_ite_modifyHead]]
  simp only [CLI.output, h]
  rfl

def RPC.nullHandle (_ : Nat) : Id (Except RPC.Error Value) := pure (.ok .null)

end ExactJSON
