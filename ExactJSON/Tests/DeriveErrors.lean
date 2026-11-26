module

import ExactJSON
meta import ExactJSON

open ExactJSON

/--
error: `x` and `x?` would both be written under the key "x"
-/
#guard_msgs in
structure Twice where
  x : Nat
  x? : Option Nat
  deriving ToValue

/--
error: `x` and `x?` would both be written under the key "x"
-/
#guard_msgs in
inductive TwiceArgs where
  | c (x : Nat) (x? : Option Nat)
  deriving FromValue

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
deriving instance ToValue for Even

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (head : Nat) (tail : Vec n) : Vec (n + 1)

/--
error: deriving ExactJSON instances for indexed families is not supported
-/
#guard_msgs in
deriving instance FromValue for Vec

structure Pos where
  n : Nat
  pos : 0 < n

/--
error: field `pos` is a proof, which JSON does not hold
-/
#guard_msgs in
deriving instance ToValue for Pos

structure Sized where
  n : Nat
  v : Fin n

/--
error: the type of field `v` depends on another field
-/
#guard_msgs in
deriving instance ToValue for Sized

inductive Twin where
  | leaf
  | twin (kids : Array (Option (Option Twin)))

/--
error: field `kids` holds `Twin` other than as itself or inside arrays, lists, options of it and pairs
-/
#guard_msgs in
deriving instance ToValue for Twin

inductive Fn where
  | mk (f : Nat → Fn)

/--
error: field `f` holds `Fn` other than as itself or inside arrays, lists, options of it and pairs
-/
#guard_msgs in
deriving instance ToValue for Fn

structure Raw where
  v : Value

/--
error: failed to synthesize instance of type class
  ToValue Value

Hint: Adding the command `deriving instance ExactJSON.ToValue for ExactJSON.Value` may allow Lean to derive the missing instance.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
deriving instance ToValue for Raw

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
