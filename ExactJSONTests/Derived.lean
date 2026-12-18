module

import ExactJSON
import ExactJSON.Solution
meta import ExactJSON

open ExactJSON

def decodeText {α : Type} [ToValue α] [FromValue α] (s : String) : Except String α :=
  ((Value.reader 10000).decode.run s.toUTF8).mapError DecodeError.text

def ff (x : Float) : FiniteFloat := (FiniteFloat.ofFloat? x).get!

universe u

structure Empty0 where

derive_json Empty0

structure Pair (α β : Type) where
  fst : α
  snd? : Option β

derive_json Pair

inductive Chain (α : Type) where
  | done
  | link (head : α) (rest : Chain α)

derive_json Chain

structure Triple extends Pair Nat String where
  z : Int

derive_json Triple

structure UBox (α : Type u) where
  x : α

derive_json UBox

inductive Op where
  | lit (n : Nat)
  | neg (arg : Op)
  | add (lhs rhs : Op)
  | call (name : String) (args : Array Nat) (flag : Option Bool)
  | nop

derive_json Op

inductive Implicit where
  | mk {n : Nat} (tag : String)
  | pick (b : Bool) {k : Int}

derive_json Implicit

#guard (toValue (@Implicit.mk 3 "t")).render == "{\"mk\":{\"n\":3,\"tag\":\"t\"}}"
#guard (toValue (@Implicit.pick true 2)).render == "{\"pick\":{\"b\":true,\"k\":2}}"

structure Wide where
  a01 : Nat
  a02 : String
  a03? : Option Int
  a04 : Bool
  a05 : Array (Option Nat)
  a06? : Option (List String)
  a07 : Char
  a08 : UInt8
  a09 : Int64
  a10 : FiniteFloat
  a11 : Nat × String
  a12 : Op

derive_json Wide

def wide : Wide :=
  { a01 := 1, a02 := "two", a03? := none, a04 := true, a05 := #[some 5, none], a06? := some ["x"],
    a07 := 'é', a08 := 255, a09 := -9, a10 := ff 0.1, a11 := (11, "eleven"), a12 := .add (.lit 1) (.neg (.lit 2)) }

example (p : Pair Nat String) (h : (toValue p).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue p).render.toUTF8 = .ok p := decode_render p h
example (c : Chain (Pair Int Bool)) (h : (toValue c).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue c).render.toUTF8 = .ok c := decode_render c h
example (t : Triple) (h : (toValue t).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue t).render.toUTF8 = .ok t := decode_render t h
example (b : UBox (Array Op)) (h : (toValue b).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue b).render.toUTF8 = .ok b := decode_render b h
example (w : Wide) (h : (toValue w).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue w).render.toUTF8 = .ok w := decode_render w h
example (e : Empty0) (h : (toValue e).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue e).render.toUTF8 = .ok e := decode_render e h

structure Tagged where
  labels : Std.ExtTreeMap String String
  counts? : Option (Std.ExtTreeMap String Nat)

derive_json Tagged

def labels (keys : List String) : Std.ExtTreeMap String String :=
  keys.foldl (fun m k => m.insert k (k ++ "!")) {}

example (t : Tagged) (h : (toValue t).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue t).render.toUTF8 = .ok t := decode_render t h
example : labels ["a", "b", "c", "d"] = labels ["c", "a", "d", "b"] := by decide

#guard (toValue ({ labels := labels ["team", "env"], counts? := none } : Tagged)).render ==
  "{\"labels\":{\"env\":\"env!\",\"team\":\"team!\"}}"
#guard (decodeText "{\"labels\":{\"b\":\"x\",\"a\":\"y\"}}" : Except String Tagged).isOk

#guard (toValue ({} : Empty0)).render == "{}"
#guard (toValue ({ fst := 1, snd? := some "s" } : Pair Nat String)).render == "{\"fst\":1,\"snd\":\"s\"}"
#guard (toValue ({ fst := 1, snd? := none } : Pair Nat String)).render == "{\"fst\":1}"
#guard (toValue (Chain.link 1 (.link 2 .done))).render ==
  "{\"link\":{\"head\":1,\"rest\":{\"link\":{\"head\":2,\"rest\":{\"done\":{}}}}}}"
#guard (toValue ({ fst := 1, snd? := none, z := -3 } : Triple)).render == "{\"fst\":1,\"z\":-3}"
#guard (toValue (Op.call "f" #[1, 2] none)).render == "{\"call\":{\"args\":[1,2],\"name\":\"f\"}}"
#guard (toValue (Op.neg (.lit 4))).render == "{\"neg\":{\"arg\":{\"lit\":{\"n\":4}}}}"
#guard (toValue Op.nop).render == "{\"nop\":{}}"
#guard (toValue wide).render == "{\"a01\":1,\"a02\":\"two\",\"a04\":true,\"a05\":[5,null],\"a06\":[\"x\"],\"a07\":\"é\",\"a08\":255,\"a09\":-9,\"a10\":0.1,\"a11\":[11,\"eleven\"],\"a12\":{\"add\":{\"lhs\":{\"lit\":{\"n\":1}},\"rhs\":{\"neg\":{\"arg\":{\"lit\":{\"n\":2}}}}}}}"
#guard ((decodeText (toValue wide).render : Except String Wide).map (fun a => (toValue a).render)).toOption == some ((toValue wide).render)
#guard !(decodeText "{\"fst\":1,\"snd\":null}" : Except String (Pair Nat String)).isOk
#guard !(decodeText "{\"snd\":\"s\"}" : Except String (Pair Nat String)).isOk
#guard ((decodeText "{\"fst\":1,\"zz\":0}" : Except String (Pair Nat String)).map (fun a => (toValue a).render)).toOption == some "{\"fst\":1}"
#guard !(decodeText "{\"lit\":{\"n\":1},\"nop\":{}}" : Except String Op).isOk
#guard !(decodeText "{\"call\":{\"name\":\"f\"}}" : Except String Op).isOk

def rejects (α : Type) [FromValue α] (v : Value) : Bool := !(fromValue? v : Except String α).isOk

def keeps (α : Type) [ToValue α] [FromValue α] (v w : Value) : Bool :=
  (fromValue? v : Except String α).toOption.map toValue == some w

example (p : Pair Nat String) (w : Value) (h : fromValue? w = .ok p) :
    FromValue.view (α := Pair Nat String) w = toValue p := LawfulValue.fromValue_exact p w h
example (c : Chain (Pair Int Bool)) (w : Value) :
    fromValue? w = .ok c ↔ FromValue.view (α := Chain (Pair Int Bool)) w = toValue c := LawfulValue.fromValue_iff c w
example (o : Op) (w : Value) : fromValue? w = .ok o ↔ FromValue.view (α := Op) w = toValue o := LawfulValue.fromValue_iff o w
example : ExactCodec (toValue : LocalDate → Value) := LawfulValue.exactCodec fun _ => rfl
example (w : Value) : (Value.keepWith [("x", id), ("y", id)] w).Part w :=
  Value.keepWith_part (fun p hp u => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact Value.Part.refl u) w
example : ¬ (Value.string "1").Part (.integer 1) := nofun
example (x : Wide) (w : Value) : fromValue? w = .ok x ↔ FromValue.view (α := Wide) w = toValue x :=
  LawfulValue.fromValue_iff x w

#guard FromValue.view (α := Pair Nat String) (.tableOf [("fst", .integer 1), ("zz", .integer 0)]) ==
  .tableOf [("fst", .integer 1)]
#guard keeps (Pair Nat String) (.tableOf [("fst", .integer 1), ("zz", .integer 0)]) (.tableOf [("fst", .integer 1)])
#guard keeps (Pair Nat String) (.tableOf [("a", .null), ("fst", .integer 1), ("snd", .string "s"), ("zz", .integer 0)])
  (.tableOf [("fst", .integer 1), ("snd", .string "s")])
#guard keeps Empty0 (.tableOf [("x", .null)]) (.tableOf [])
#guard keeps Op (.tableOf [("add", .tableOf [("lhs", .tableOf [("nop", .tableOf [])]), ("rhs", .tableOf [("nop", .tableOf [])]),
    ("zz", .null)])])
  (.tableOf [("add", .tableOf [("lhs", .tableOf [("nop", .tableOf [])]), ("rhs", .tableOf [("nop", .tableOf [])])])])
#guard keeps Op (.tableOf [("lit", .tableOf [("n", .integer 1), ("m", .null)]), ("zz", .null)])
  (.tableOf [("lit", .tableOf [("n", .integer 1)])])
#guard keeps Op (.tableOf [("nop", .tableOf [("x", .null)])]) (toValue Op.nop)
#guard keeps (Chain Nat) (.tableOf [("link", .tableOf [("head", .integer 1), ("rest", .tableOf [("done", .tableOf [])]),
    ("z", .null)])])
  (toValue (Chain.link 1 .done))
#guard rejects (Pair Nat String) (.tableOf [("snd", .string "s")])
#guard rejects (Pair Nat String) (.tableOf [("fst", .integer 1), ("snd", .null)])
#guard rejects Op (.tableOf [("nop", .null)])
#guard rejects Op (.string "nop")
#guard rejects Op (.string "lit")
#guard rejects Op (.tableOf [("lit", .integer 1)])
#guard rejects Op (.tableOf [("lit", .tableOf [("n", .string "1")])])
#guard rejects Op (.tableOf [("call", .array #[.string "f", .array #[]])])
#guard rejects Op (.tableOf [("call", .tableOf [("args", .array #[]), ("flag", .null), ("name", .string "f")])])
#guard rejects Op (.tableOf [("lit", .tableOf [("n", .integer 1)]), ("neg", .tableOf [("arg", .tableOf [("nop", .tableOf [])])])])
#guard rejects Op (.tableOf [("other", .tableOf [])])
#guard rejects (Chain Nat) (.tableOf [("link", .tableOf [("head", .integer 1), ("rest", .tableOf [("done", .null)])])])
#guard !rejects (Chain Nat) (toValue (Chain.link 1 .done))

namespace Domain

structure Req1 where
  a : Nat

derive_json Req1

structure Req2 where
  a : Nat
  b : String

derive_json Req2

structure ReqDefault where
  a : Nat
  b : Nat := 0

derive_json ReqDefault

structure ReqNested where
  inner : Req2
  items : List Req1
  pair : Req1 × FiniteFloat
  map : Std.ExtTreeMap String Req1

derive_json ReqNested

structure Opt1 where
  a? : Option Nat

derive_json Opt1

structure OptOpt where
  a? : Option (Option Nat)
  b : Bool

derive_json OptOpt

structure ReqExt extends Req2 where
  c : FiniteFloat

derive_json ReqExt

structure ReqParam (α : Type) where
  a : α
  b : Nat

derive_json ReqParam

inductive Shapes where
  | none0
  | named1 (a : Nat)
  | named2 (a : Nat) (b : String)
  | namedOpt (a? : Option Nat)
  | namedMixed (a : Nat) (b? : Option String)

derive_json Shapes

inductive Tree where
  | leaf
  | wrap (inner : Tree)
  | pairOf (left right : Tree)
  | node (left : Tree) (value : Nat) (right : Tree)
  | only (child : Tree)
  | maybe (label? : Option String) (rest : Tree)

derive_json Tree

example (x : Req1) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : Req2) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : ReqDefault) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : ReqNested) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : Opt1) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : OptOpt) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : ReqExt) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : ReqParam (Array Req1)) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : Shapes) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (x : Tree) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h

#guard (toValue ({ a := 1 } : Req1)).render == "{\"a\":1}"
#guard (toValue ({ a := 1 } : ReqDefault)).render == "{\"a\":1,\"b\":0}"
#guard (toValue ({ a? := some none, b := true } : OptOpt)).render == "{\"a\":null,\"b\":true}"
#guard (toValue [Shapes.none0, .named1 3, .named2 4 "q", .namedOpt none, .namedMixed 5 (some "r")]).render ==
  "[{\"none0\":{}},{\"named1\":{\"a\":3}},{\"named2\":{\"a\":4,\"b\":\"q\"}},{\"namedOpt\":{}},{\"namedMixed\":{\"a\":5,\"b\":\"r\"}}]"
#guard (toValue (Tree.node (.wrap .leaf) 7 (.maybe (some "m") (.only .leaf)))).render ==
  "{\"node\":{\"left\":{\"wrap\":{\"inner\":{\"leaf\":{}}}},\"right\":{\"maybe\":{\"label\":\"m\",\"rest\":{\"only\":{\"child\":{\"leaf\":{}}}}}},\"value\":7}}"
#guard !(decodeText "{\"a\":1,\"b\":null}" : Except String Req2).isOk
#guard !(decodeText "{\"b\":\"x\"}" : Except String Req2).isOk

example (s : Shapes) (w : Value) : fromValue? w = .ok s ↔ FromValue.view (α := Shapes) w = toValue s :=
  LawfulValue.fromValue_iff s w
example (t : Tree) (w : Value) : fromValue? w = .ok t ↔ FromValue.view (α := Tree) w = toValue t :=
  LawfulValue.fromValue_iff t w
example (x : OptOpt) (w : Value) : fromValue? w = .ok x ↔ FromValue.view (α := OptOpt) w = toValue x :=
  LawfulValue.fromValue_iff x w

#guard ((decodeText "{\"a\":1,\"z\":true}" : Except String Req1).map (fun a => (toValue a).render)).toOption == some "{\"a\":1}"
#guard ((decodeText "{}" : Except String Opt1).map (·.a?.isNone)).toOption == some true
#guard ((decodeText "{\"b\":true}" : Except String OptOpt).map (·.a?.isNone)).toOption == some true
#guard ((decodeText "{\"inner\":{\"a\":1,\"b\":\"s\",\"c\":2},\"items\":[{\"a\":2,\"d\":[]}],\"map\":{\"k\":{\"a\":3,\"e\":1}},\"pair\":[{\"a\":4,\"f\":0},0.5],\"z\":null}" :
    Except String ReqNested).map (fun a => (toValue a).render)).toOption ==
  some "{\"inner\":{\"a\":1,\"b\":\"s\"},\"items\":[{\"a\":2}],\"map\":{\"k\":{\"a\":3}},\"pair\":[{\"a\":4},0.5]}"
#guard keeps Tree (.tableOf [("node", .tableOf [("left", .tableOf [("leaf", .tableOf [])]), ("right", .tableOf [("wrap",
    .tableOf [("inner", .tableOf [("leaf", .tableOf [("y", .null)])])]), ("x", .null)]), ("value", .integer 3), ("w", .null)])])
  (toValue (Tree.node .leaf 3 (.wrap .leaf)))
#guard keeps Shapes (.tableOf [("namedMixed", .tableOf [("a", .integer 5), ("c", .null)]), ("other", .null)])
  (toValue (Shapes.namedMixed 5 none))
#guard rejects Shapes (.tableOf [("named1", .tableOf [("a", .integer 1)]), ("named2", .tableOf [("a", .integer 2),
  ("b", .string "q")])])

#guard rejects Opt1 (.tableOf [("a", .null)])
#guard !rejects OptOpt (.tableOf [("a", .null), ("b", .boolean true)])
#guard rejects OptOpt (.tableOf [("a", .null), ("b", .null)])
#guard rejects ReqDefault (.tableOf [("a", .integer 1)])
#guard rejects Shapes (.tableOf [("namedOpt", .tableOf [("a", .null)])])
#guard !rejects Shapes (.tableOf [("none0", .tableOf [])])
#guard rejects Shapes (.string "none0")
#guard rejects Shapes (.tableOf [("named1", .array #[.integer 1])])
#guard rejects Tree (.tableOf [("wrap", .tableOf [("inner", .tableOf [("leaf", .null)])])])
#guard rejects Tree (.tableOf [("wrap", .tableOf [("leaf", .tableOf [])])])
#guard rejects Tree (.tableOf [("maybe", .tableOf [("label", .null), ("rest", .tableOf [("leaf", .tableOf [])])])])

structure Price where
  amount : Decimal
  cost? : Option Decimal

derive_json Price

example (x : Price) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h

#guard (toValue ({ amount := ⟨1999, -2, by decide⟩, cost? := none } : Price)).render == "{\"amount\":19.99}"

end Domain

namespace Nested

inductive Outline where
  | item (title : String)
  | part (title : String) (children : Array Outline)

derive_json Outline

inductive Forest where
  | leaf (n : Nat)
  | grove (trees : List Forest) (best? : Option Forest) (pairs : Array (Option (Forest × Nat)))

derive_json Forest

structure Thread where
  text : String
  reply? : Option Thread

derive_json Thread

structure Dir where
  name : String
  subdirs : Array Dir

derive_json Dir

def deep : Outline := .part "a" #[.item "b", .part "c" #[.part "d" #[.item "e"], .part "f" #[]]]

def forest : Forest :=
  .grove [.leaf 1, .grove [] none #[]] (some (.leaf 2)) #[none, some (.grove [.leaf 3] none #[some (.leaf 4, 5)], 6)]

def thread : Thread := ⟨"a", some ⟨"b", some ⟨"c", none⟩⟩⟩

def dir : Dir := ⟨"/", #[⟨"bin", #[]⟩, ⟨"usr", #[⟨"lib", #[]⟩]⟩]⟩

#guard ((decodeText ((toValue deep).render) : Except String Outline).map (fun a => (toValue a).render)).toOption == some ((toValue deep).render)
#guard ((decodeText ((toValue forest).render) : Except String Forest).map (fun a => (toValue a).render)).toOption == some ((toValue forest).render)
#guard ((decodeText ((toValue thread).render) : Except String Thread).map (fun a => (toValue a).render)).toOption == some ((toValue thread).render)
#guard ((decodeText ((toValue dir).render) : Except String Dir).map (fun a => (toValue a).render)).toOption == some ((toValue dir).render)

#guard (toValue (Outline.part "x" #[])).render == "{\"part\":{\"children\":[],\"title\":\"x\"}}"
#guard (toValue (Forest.grove [] none #[])).render == "{\"grove\":{\"pairs\":[],\"trees\":[]}}"
#guard (toValue thread).render == "{\"reply\":{\"reply\":{\"text\":\"c\"},\"text\":\"b\"},\"text\":\"a\"}"
#guard (toValue (Forest.grove [] none #[none, some (.leaf 1, 2)])).render ==
  "{\"grove\":{\"pairs\":[null,[{\"leaf\":{\"n\":1}},2]],\"trees\":[]}}"

#guard ((decodeText "{\"part\":{\"children\":[{\"item\":{\"title\":\"b\",\"z\":1}}],\"title\":\"a\"}}" :
  Except String Outline).map (fun a => (toValue a).render)).toOption == some "{\"part\":{\"children\":[{\"item\":{\"title\":\"b\"}}],\"title\":\"a\"}}"
#guard keeps Outline (.tableOf [("part", .tableOf [("children", .array #[.tableOf [("item", .tableOf [("title", .string "b"),
    ("z", .null)])]]), ("extra", .integer 1), ("title", .string "a")])])
  (toValue (Outline.part "a" #[.item "b"]))
#guard keeps Thread (.tableOf [("reply", .tableOf [("note", .null), ("text", .string "b")]), ("text", .string "a")])
  (toValue (Thread.mk "a" (some ⟨"b", none⟩)))
#guard keeps Dir (.tableOf [("name", .string "/"), ("subdirs", .array #[.tableOf [("mode", .integer 7), ("name", .string "x"),
    ("subdirs", .array #[])]])])
  (toValue (Dir.mk "/" #[⟨"x", #[]⟩]))

#guard rejects Outline (.tableOf [("part", .tableOf [("children", .array #[.integer 1]), ("title", .string "a")])])
#guard rejects Outline (.tableOf [("part", .tableOf [("children", .string "x"), ("title", .string "a")])])
#guard rejects Outline (.tableOf [("part", .tableOf [("children", .array #[.tableOf [("item", .tableOf [])]]),
  ("title", .string "a")])])
#guard rejects Thread (.tableOf [("reply", .null), ("text", .string "a")])
#guard rejects Forest (.tableOf [("grove", .tableOf [("pairs", .array #[.array #[.tableOf [("leaf", .tableOf [("n", .integer 1)])]]]),
  ("trees", .array #[])])])
#guard rejects Dir (.tableOf [("name", .string "/"), ("subdirs", .array #[.null])])

example (p q : Pair Nat String)
    (h : fromValue? (.tableOf [("fst", .integer 1), ("snd", .string "s"), ("zz", .null)]) = .ok p)
    (hq : (toValue q).Part (.tableOf [("fst", .integer 1), ("snd", .string "s"), ("zz", .null)])) :
    (toValue q).Part (toValue p) :=
  LawfulValue.read_greatest h q hq

#guard (fromValue? (.tableOf [("fst", .integer 1), ("snd", .string "s"), ("zz", .null)]) :
  Except String (Pair Nat String)).isOk

namespace HandWritten

inductive Ending where
  | landed
  | handedBack
  | died
  deriving DecidableEq, Repr

def Ending.label : Ending → String
  | .landed => "landed"
  | .handedBack => "handed-back"
  | .died => "died"

def endingOf (s : String) : Option Ending := [Ending.landed, .handedBack, .died].find? (·.label == s)

instance : ToValue Ending := ⟨fun e => .string e.label⟩

instance : FromValue Ending where
  fromValue?
    | .string s => match endingOf s with
      | some e => .ok e
      | none => .error s!"not how a lane ends: {s}"
    | _ => .error "not how a lane ends"

instance : NotNull Ending := ⟨fun _ h => nomatch h⟩

instance : LawfulValue Ending where
  fromValue_iff e w := by
    show _ ↔ w = toValue e
    constructor
    · intro h
      cases w with
      | string s =>
        simp only [fromValue?] at h
        split at h
        · cases h
          have := List.find?_some ‹endingOf s = some _›
          simp only [beq_iff_eq] at this
          exact congrArg Value.string this.symm
        · cases h
      | _ => cases h
    · rintro rfl
      cases e <;> rfl
  view_toValue _ := rfl
  view_part w := Value.Part.refl w
  view_max _ _ h := h

end HandWritten

example : LawfulValue Outline := inferInstance
example : LawfulValue Forest := inferInstance
example : LawfulValue Thread := inferInstance
example (x : Outline) (h : (toValue x).depth ≤ 64) :
    (Value.reader 64).decode.run (toValue x).render.toUTF8 = .ok x := decode_render x h
example (w : Value) (t : Thread) (h : fromValue? w = .ok t) : FromValue.view (α := Thread) w = toValue t :=
  LawfulValue.fromValue_exact t w h

end Nested
