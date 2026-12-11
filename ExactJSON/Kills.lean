module

public import ExactJSON.ReadSpec
public import ExactJSON.CLI.Spec
public import ExactJSON.RPC.Spec

/-!
What the kills of `Challenge.lean` refute wrong implementations with: a reader and a handler to run them on, and what
the specs make of a few bytes.
-/

@[expose] public section

namespace ExactJSON

universe u w

/-- A reader that takes every byte and reads any bytes as the one value of `PUnit`. -/
def unitReader : ByteReader.{u} PUnit.{1} PUnit.{w + 1} :=
  { State := PUnit, start := ⟨⟩, step := fun _ _ => .ok ⟨⟩, finish := fun _ => .ok ⟨⟩ }

/-- One line feed is one line, of no bytes. -/
theorem eachLine_one {ε : Type} {β : Type w} (f : ByteArray → Except ε β) :
    readEachLine f ⟨#[10]⟩ = #[(f ⟨#[]⟩).mapError .refused] := by
  simp [readEachLine, List.splitOn_cons_eq_ite_modifyHead]

/-- A byte that is not a record separator, before any, is bytes before the first element. -/
theorem eachElement_unstarted {ε : Type} {β : Type w} (f : ByteArray → Except ε β) {x : UInt8} (hx : x ≠ 30) :
    readEachElement f ⟨#[x]⟩ = #[.error .unstarted] := by
  simp [readEachElement, List.splitOn_cons_eq_ite_modifyHead, hx]

/-- The text `1`, with no line feed, is one JSON text, which `exactjson` writes as one part. -/
theorem CLI.output_one (read : ByteArray → Except ReadError Value) (render : Value → String) :
    (CLI.output read render ⟨#[49]⟩).size = 1 := by
  have h : CLI.framing read ⟨#[49]⟩ = .text := by
    unfold CLI.framing
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
      show (⟨#[49]⟩ : ByteArray).data.toList.splitOn 10 = [[49]] by simp [List.splitOn_cons_eq_ite_modifyHead]]
  simp only [CLI.output, h]
  rfl

/-- A handler of calls of natural numbers that answers each with null. -/
def RPC.nullHandle (_ : Nat) : Id (Except RPC.Error Value) := pure (.ok .null)

end ExactJSON
