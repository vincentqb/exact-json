module

public import ExactJSON.Value

@[expose] public section

namespace ExactJSON.Example

structure Point where
  x : Int
  y : Int
  label? : Option String

inductive Shape where
  | dot
  | circle (radius : Nat)
  | rect (width height : Nat)
  | tagged : Nat → Shape
  | pair : Nat → String → Shape
  | scaled (factor : Nat) (inner : Shape)

structure Envelope where
  id : Nat
  note? : Option (Option String)
  shape : Shape

inductive Outline where
  | item (title : String)
  | part (title : String) (children : Array Outline)

structure Thread where
  text : String
  reply? : Option Thread

inductive Event where
  | opened (path : String)
  | closed (path : String) (code : Nat)
  | ping

inductive Call where
  | move (source target : String)
  | echo : String → Call
  | exit

inductive Ref where
  | name : String → Ref
  | number : Int → Ref

inductive Outcome where
  | ok (result : Nat)
  | fail (error : String)

end ExactJSON.Example
