module

import ExactJSON
meta import ExactJSON

open ExactJSON

structure Twice where
  x : Nat
  x? : Option Nat

/--
error: `x` and `x?` would both be written under the key "x"
-/
#guard_msgs in
derive_json ToValue for Twice

inductive TwiceArgs where
  | c (x : Nat) (x? : Option Nat)

/--
error: `x` and `x?` would both be written under the key "x"
-/
#guard_msgs in
derive_json FromValue for TwiceArgs

mutual
inductive Even where
  | zero
  | succ (n : Odd)
inductive Odd where
  | succ (n : Even)
end

/--
error: deriving ExactJSON instances for mutual inductive types is not supported
-/
#guard_msgs in
derive_json ToValue for Even

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (head : Nat) (tail : Vec n) : Vec (n + 1)

/--
error: deriving ExactJSON instances for indexed families is not supported
-/
#guard_msgs in
derive_json FromValue for Vec

structure Pos where
  n : Nat
  pos : 0 < n

/--
error: field `pos` is a proof, which JSON does not hold
-/
#guard_msgs in
derive_json ToValue for Pos

structure Sized where
  n : Nat
  v : Fin n

/--
error: the type of field `v` depends on another field
-/
#guard_msgs in
derive_json ToValue for Sized

inductive Twin where
  | leaf
  | twin (kids : Array (Option (Option Twin)))

/--
error: field `kids` holds `Twin` other than as itself or inside arrays, lists, options of it and pairs
-/
#guard_msgs in
derive_json ToValue for Twin

inductive Fn where
  | mk (f : Nat → Fn)

/--
error: field `f` holds `Fn` other than as itself or inside arrays, lists, options of it and pairs
-/
#guard_msgs in
derive_json ToValue for Fn

structure Raw where
  v : Value

/--
error: failed to synthesize instance of type class
  ToValue Value

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
derive_json ToValue for Raw

/--
error: failed to synthesize
  ToValue Raw

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth ToValue Raw

structure Kept where
  n : Nat

/--
error: failed to synthesize instance of type class
  ToValue Value

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
derive_json Kept, Raw

/--
error: failed to synthesize
  ToValue Kept

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth ToValue Kept

def notAType : Nat := 0

/--
error: ExactJSON instances are derived for an inductive type, not for `notAType`
-/
#guard_msgs in
derive_json notAType

/--
error: an ExactJSON style is set on an inductive type, not on `notAType`
-/
#guard_msgs in
derive_json (untagged) notAType

/--
error: a structure is written as a table of its fields; a style applies to an inductive type with constructors
-/
#guard_msgs in
derive_json (internal "kind") Kept

/--
error: an ExactJSON style is `(internal "tag")`, `(adjacent "tag" "content")` or `(untagged)`
-/
#guard_msgs in
derive_json (internal) Twin

/--
error: derive_json derives `ExactJSON.ToValue`, `ExactJSON.FromValue` and `ExactJSON.LawfulValue`, not `Repr`
-/
#guard_msgs in
derive_json Repr for Kept

/--
error: could not synthesize default value for field 'valid' of 'ExactJSON.LocalTime' using tactics
---
error: Tactic `decide` proved that the proposition
  LocalTime.Valid 0 0 0 1000000000
is false
-/
#guard_msgs in
example : LocalTime := { hour := 0, minute := 0, second := 0, nanosecond := 1000000000 }

/--
error: could not synthesize default value for field 'valid' of 'ExactJSON.LocalDate' using tactics
---
error: Tactic `decide` proved that the proposition
  LocalDate.Valid 2023 2 29
is false
-/
#guard_msgs in
example : LocalDate := { year := 2023, month := 2, day := 29 }

/--
error: could not synthesize default value for field 'normal' of 'ExactJSON.Decimal' using tactics
---
error: Tactic `decide` proved that the proposition
  Decimal.Normal 150 (-2)
is false
-/
#guard_msgs in
example : Decimal := { negative := false, digits := 150, exponent := -2 }

/--
error: could not synthesize default value for field 'normal' of 'ExactJSON.Decimal' using tactics
---
error: Tactic `decide` proved that the proposition
  Decimal.Normal 0 3
is false
-/
#guard_msgs in
example : Decimal := { negative := true, digits := 0, exponent := 3 }

#check_failure (encode (some (none : Option Nat)))
