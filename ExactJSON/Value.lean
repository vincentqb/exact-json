module

public import Std.Data.ExtTreeMap
public import ExactJSON.Digits

public section

namespace ExactJSON

universe u

structure Decimal where
  negative : Bool
  digits : Nat
  exponent : Int
  normal : Decimal.Normal digits exponent := by decide
  deriving DecidableEq, Repr

instance : Inhabited Decimal := ⟨⟨false, 0, 0, by decide⟩⟩

namespace Decimal

@[expose] def normalize (negative : Bool) (m : Nat) (q : Int) : Decimal :=
  if h : m = 0 then ⟨negative, 0, 0, by decide⟩
  else ⟨negative, (strip m q).1, (strip m q).2, strip_normal m q (Nat.pos_of_ne_zero h)⟩

end Decimal

inductive Value where
  | null
  | string (s : String)
  | integer (n : Int)
  | decimal (d : Decimal)
  | boolean (b : Bool)
  | array (items : Array Value)
  | table (members : Array (String × Value))
  deriving Inhabited, Repr

@[expose] def keysIncreaseFrom (previous : String) : List String → Bool
  | [] => true
  | k :: rest => decide (previous < k) && keysIncreaseFrom k rest

@[expose] def keysIncrease : List String → Bool
  | [] => true
  | k :: rest => keysIncreaseFrom k rest

mutual

@[expose] def Value.isValid : Value → Bool
  | .null | .string _ | .integer _ | .boolean _ => true
  | .decimal _ => true
  | .array ⟨items⟩ => itemsValid items
  | .table ⟨members⟩ => keysIncrease (members.map (·.1)) && membersValid members

@[expose] def itemsValid : List Value → Bool
  | [] => true
  | v :: rest => v.isValid && itemsValid rest

@[expose] def membersValid : List (String × Value) → Bool
  | [] => true
  | (_, v) :: rest => v.isValid && membersValid rest

end

abbrev Value.Valid (v : Value) : Prop := v.isValid = true

@[expose] def Value.get? (v : Value) (key : String) : Option Value :=
  match v with
  | .table members => (members.find? (·.1 == key)).map (·.2)
  | _ => none

mutual

@[expose] def Value.depth : Value → Nat
  | .array ⟨items⟩ => itemsDepth items + 1
  | .table ⟨members⟩ => membersDepth members + 1
  | _ => 0

@[expose] def itemsDepth : List Value → Nat
  | [] => 0
  | v :: rest => max v.depth (itemsDepth rest)

@[expose] def membersDepth : List (String × Value) → Nat
  | [] => 0
  | (_, v) :: rest => max v.depth (membersDepth rest)

end

mutual

@[expose] def Value.isDistinct : Value → Bool
  | .array ⟨items⟩ => itemsDistinct items
  | .table ⟨members⟩ => decide ((members.map (·.1)).Nodup) && membersDistinct members
  | _ => true

@[expose] def itemsDistinct : List Value → Bool
  | [] => true
  | v :: rest => v.isDistinct && itemsDistinct rest

@[expose] def membersDistinct : List (String × Value) → Bool
  | [] => true
  | (_, v) :: rest => v.isDistinct && membersDistinct rest

end

abbrev Value.Distinct (v : Value) : Prop := v.isDistinct = true

mutual

@[expose] def Value.sorted : Value → Value
  | .array ⟨items⟩ => .array ⟨itemsSorted items⟩
  | .table ⟨members⟩ => .table ⟨(membersSorted members).mergeSort fun a b => decide (a.1 ≤ b.1)⟩
  | v => v

@[expose] def itemsSorted : List Value → List Value
  | [] => []
  | v :: rest => v.sorted :: itemsSorted rest

@[expose] def membersSorted : List (String × Value) → List (String × Value)
  | [] => []
  | (k, v) :: rest => (k, v.sorted) :: membersSorted rest

end

inductive Spelling where
  | canonical
  | any
  deriving DecidableEq, Repr

class ToValue (α : Type u) where
  toValue : α → Value

class FromValue (α : Type u) where
  fromValue? : Value → Except String α
  view : Value → Value := id

export ToValue (toValue)
export FromValue (fromValue?)

class NotNull (α : Type u) [ToValue α] : Prop where
  toValue_ne_null : ∀ a : α, toValue a ≠ .null

mutual

inductive Value.Part : Value → Value → Prop
  | null : Value.Part .null .null
  | string (s : String) : Value.Part (.string s) (.string s)
  | integer (n : Int) : Value.Part (.integer n) (.integer n)
  | decimal (d : Decimal) : Value.Part (.decimal d) (.decimal d)
  | boolean (b : Bool) : Value.Part (.boolean b) (.boolean b)
  | array {xs ys : List Value} : ItemsPart xs ys → Value.Part (.array ⟨xs⟩) (.array ⟨ys⟩)
  | table {ms ns : List (String × Value)} : MembersPart ms ns → Value.Part (.table ⟨ms⟩) (.table ⟨ns⟩)

inductive ItemsPart : List Value → List Value → Prop
  | nil : ItemsPart [] []
  | cons {x y : Value} {xs ys : List Value} : Value.Part x y → ItemsPart xs ys → ItemsPart (x :: xs) (y :: ys)

inductive MembersPart : List (String × Value) → List (String × Value) → Prop
  | nil : MembersPart [] []
  | keep {k : String} {v w : Value} {ms ns : List (String × Value)} :
    Value.Part v w → MembersPart ms ns → MembersPart ((k, v) :: ms) ((k, w) :: ns)
  | drop {m : String × Value} {ms ns : List (String × Value)} : MembersPart ms ns → MembersPart ms (m :: ns)

end

class LawfulValue (α : Type u) [ToValue α] [FromValue α] : Prop where
  fromValue_iff : ∀ (a : α) (w : Value), fromValue? w = .ok a ↔ FromValue.view (α := α) w = toValue a
  view_toValue : ∀ a : α, FromValue.view (α := α) (toValue a) = toValue a
  view_part : ∀ w : Value, (FromValue.view (α := α) w).Part w
  view_max : ∀ (b : α) (w : Value), (toValue b).Part w → (toValue b).Part (FromValue.view (α := α) w)
  toValue_valid : ∀ a : α, (toValue a).Valid

@[expose] def Value.keepWith (keys : List (String × (Value → Value))) : Value → Value
  | .table ⟨ms⟩ => .table ⟨ms.filterMap fun (k, v) => (List.lookup k keys).map fun f => (k, f v)⟩
  | v => v

inductive Value.Kind where
  | null
  | string
  | integer
  | decimal
  | boolean
  | array
  | table
  deriving DecidableEq, Repr

@[expose] def Value.kind : Value → Value.Kind
  | .null => .null
  | .string _ => .string
  | .integer _ => .integer
  | .decimal _ => .decimal
  | .boolean _ => .boolean
  | .array _ => .array
  | .table _ => .table

@[expose] def Value.kindIs (k : Value.Kind) (w : Value) : Bool := w.kind == k

@[expose] def Value.hasKey (key : String) : Value → Bool
  | .table ⟨ms⟩ => (List.lookup key ms).isSome
  | _ => false

@[expose] def Value.tagOf (tag : String) : Value → Option String
  | .table ⟨ms⟩ => match List.lookup tag ms with
    | some (.string k) => some k
    | _ => none
  | _ => none

@[expose] def Value.repeats (key : String) : Value → Bool
  | .table ⟨ms⟩ => 1 < ms.countP (·.1 == key)
  | _ => false

@[expose] def Value.keepTagged (tag : String) (cases : List (String × List (String × (Value → Value)))) (w : Value) :
    Value :=
  if Value.repeats tag w then w
  else Value.keepWith (((Value.tagOf tag w).bind fun k => List.lookup k cases).getD [(tag, id)]) w

@[expose] def Value.keepAdjacent (tag content : String) (cases : List (String × (Value → Value))) (w : Value) : Value :=
  if Value.repeats tag w then w
  else Value.keepWith [(tag, id), (content, ((Value.tagOf tag w).bind fun k => List.lookup k cases).getD id)] w

@[expose] def Value.keepUnique (cases : List ((Value → Bool) × (Value → Value))) (w : Value) : Value :=
  match cases.filter (·.1 w) with
  | [(_, f)] => f w
  | _ => w

@[expose] def ExactCodec {α : Type u} [ToValue α] [FromValue α] (f : α → Value) : Prop :=
  ∀ a, toValue a = f a ∧ (∀ w : Value, fromValue? w = .ok a ↔ w = f a) ∧ ∀ w : Value, FromValue.view (α := α) w = w

universe v

@[expose] def FramedReader.outputs {σ : Type u} {ο : Type v} (step : σ → UInt8 → σ × Option ο) (s : σ) :
    List UInt8 → σ × List ο
  | [] => (s, [])
  | x :: xs =>
    let r := step s x
    let t := FramedReader.outputs step r.1 xs
    (t.1, r.2.toList ++ t.2)

universe w

@[expose] def ByteReader.reach {σ : Type u} {ε : Type v} (step : σ → UInt8 → Except ε σ) :
    σ → List UInt8 → σ × Option Nat
  | s, [] => (s, none)
  | s, x :: xs =>
    match step s x with
    | .ok s' => let r := ByteReader.reach step s' xs; (r.1, r.2.map (· + 1))
    | .error _ => (s, some 0)

structure ByteReader (ε : Type v) (β : Type w) : Type (max (u + 1) v w) where
  State : Type u
  start : State
  step : State → UInt8 → Except ε State
  feed : State → ByteArray → State × Option Nat := fun s b => ByteReader.reach step s b.data.toList
  finish : State → Except ε β
  feed_eq : ∀ s b, feed s b = ByteReader.reach step s b.data.toList := by intros; rfl

structure FramedReader (ε : Type v) (β : Type w) : Type (max (u + 1) v w) where
  State : Type u
  start : State
  step : State → UInt8 → State × Option (Except ε β)
  feed : State → ByteArray → State × Array (Except ε β) := fun s b =>
    let r := FramedReader.outputs step s b.data.toList
    (r.1, r.2.toArray)
  finish : State → Option (Except ε β)
  feed_eq : ∀ s b, feed s b = let r := FramedReader.outputs step s b.data.toList; (r.1, r.2.toArray) := by intros; rfl

end ExactJSON
