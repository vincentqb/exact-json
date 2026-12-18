module

public import ExactJSON.Equality

@[expose] public section

namespace ExactJSON

structure Pointer where
  tokens : List String
  deriving DecidableEq, Repr, Inhabited

namespace Pointer

def escape (t : String) : String :=
  String.join (t.toList.map fun c => if c = '~' then "~0" else if c = '/' then "~1" else c.toString)

def text (p : Pointer) : String := String.join (p.tokens.map fun t => "/" ++ escape t)

end Pointer

def arrayIndex? (t : String) : Option Nat :=
  match t.toList with
  | ['0'] => some 0
  | c :: cs =>
    if '1' ≤ c ∧ c ≤ '9' ∧ cs.all Char.isDigit then
      some ((c :: cs).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
    else none
  | [] => none

namespace Value

def child? (v : Value) (t : String) : Option Value :=
  match v with
  | .table _ => v.get? t
  | .array items => (arrayIndex? t).bind (items[·]?)
  | _ => none

def at? (v : Value) (p : Pointer) : Option Value := p.tokens.foldlM child? v

def addAt? (c : Value) (t : String) (x : Value) : Option Value :=
  match c with
  | .table ms => some (tableOf ((t, x) :: ms.toList))
  | .array items =>
    if t = "-" then some (.array (items.push x))
    else (arrayIndex? t).bind fun i =>
      if i ≤ items.size then some (.array ⟨items.toList.take i ++ x :: items.toList.drop i⟩) else none
  | _ => none

def removeAt? (c : Value) (t : String) : Option Value :=
  match c with
  | .table ms =>
    if (c.get? t).isSome then some (.table (Members.ofSorted none (ms.toList.filter (·.1 != t)))) else none
  | .array items => (arrayIndex? t).bind fun i =>
    if i < items.size then some (.array ⟨items.toList.eraseIdx i⟩) else none
  | _ => none

def replaceAt? (c : Value) (t : String) (x : Value) : Option Value :=
  match c with
  | .table ms => if (c.get? t).isSome then some (tableOf ((t, x) :: ms.toList)) else none
  | .array items => (arrayIndex? t).bind fun i =>
    if i < items.size then some (.array ⟨items.toList.set i x⟩) else none
  | _ => none

def editAt? (f : Value → String → Option Value) : Value → List String → Option Value
  | _, [] => none
  | v, [t] => f v t
  | v, t :: ts => do
    let c ← v.child? t
    let c' ← editAt? f c ts
    v.replaceAt? t c'

def add? (v : Value) (p : Pointer) (x : Value) : Option Value :=
  match p.tokens with
  | [] => some x
  | ts => editAt? (fun c t => c.addAt? t x) v ts

def remove? (v : Value) (p : Pointer) : Option Value := editAt? removeAt? v p.tokens

def replace? (v : Value) (p : Pointer) (x : Value) : Option Value :=
  match p.tokens with
  | [] => some x
  | ts => editAt? (fun c t => c.replaceAt? t x) v ts

end Value

inductive Operation where
  | add (path : Pointer) (value : Value)
  | remove (path : Pointer)
  | replace (path : Pointer) (value : Value)
  | move (source path : Pointer)
  | copy (source path : Pointer)
  | test (path : Pointer) (value : Value)
  deriving DecidableEq, Repr

namespace Operation

def apply : Operation → Value → Option Value
  | .add p x, v => v.add? p x
  | .remove p, v => v.remove? p
  | .replace p x, v => v.replace? p x
  | .move f p, v => do
    let x ← v.at? f
    if f = p then some v
    else if f.tokens.isPrefixOf p.tokens then none
    else (← v.remove? f).add? p x
  | .copy f p, v => do v.add? p (← v.at? f)
  | .test p x, v => if v.at? p = some x then some v else none

def under (p : Pointer) : Operation → Operation
  | .add q x => .add ⟨p.tokens ++ q.tokens⟩ x
  | .remove q => .remove ⟨p.tokens ++ q.tokens⟩
  | .replace q x => .replace ⟨p.tokens ++ q.tokens⟩ x
  | .move f q => .move ⟨p.tokens ++ f.tokens⟩ ⟨p.tokens ++ q.tokens⟩
  | .copy f q => .copy ⟨p.tokens ++ f.tokens⟩ ⟨p.tokens ++ q.tokens⟩
  | .test q x => .test ⟨p.tokens ++ q.tokens⟩ x

def toValue : Operation → Value
  | .add p x => Value.tableOf [("op", .string "add"), ("path", .string p.text), ("value", x)]
  | .remove p => Value.tableOf [("op", .string "remove"), ("path", .string p.text)]
  | .replace p x => Value.tableOf [("op", .string "replace"), ("path", .string p.text), ("value", x)]
  | .move f p => Value.tableOf [("from", .string f.text), ("op", .string "move"), ("path", .string p.text)]
  | .copy f p => Value.tableOf [("from", .string f.text), ("op", .string "copy"), ("path", .string p.text)]
  | .test p x => Value.tableOf [("op", .string "test"), ("path", .string p.text), ("value", x)]

def view (w : Value) : Value :=
  let takes : List String := match w.get? "op" with
    | some (.string "add") | some (.string "replace") | some (.string "test") => ["value"]
    | some (.string "move") | some (.string "copy") => ["from"]
    | _ => []
  Value.keepWith ((["op", "path"] ++ takes).map fun k => (k, id)) w

end Operation

instance : ToValue Operation := ⟨Operation.toValue⟩

def Value.patch (v : Value) (ops : Array Operation) : Option Value := ops.foldlM (fun v op => op.apply v) v

mutual

def Value.diffSpec : Value → Value → Array Operation
  | .table ms, .table ns =>
    membersDiff ms ns ++
      ((ns.toList.filter fun m => ((Value.table ms).get? m.1).isNone).map fun m => Operation.add ⟨[m.1]⟩ m.2).toArray
  | .array ⟨xs⟩, .array ⟨ys⟩ => itemsDiff 0 xs ys
  | a, b => if a = b then #[] else #[.replace ⟨[]⟩ b]

def membersDiff {lo : Option String} : Members lo → Members none → Array Operation
  | .nil, _ => #[]
  | .cons k _ x rest, ns =>
    (match (Value.table ns).get? k with
      | some y => (Value.diffSpec x y).map (·.under ⟨[k]⟩)
      | none => #[.remove ⟨[k]⟩]) ++ membersDiff rest ns

def itemsDiff (i : Nat) : List Value → List Value → Array Operation
  | x :: xs, y :: ys => (Value.diffSpec x y).map (·.under ⟨[toString i]⟩) ++ itemsDiff (i + 1) xs ys
  | xs, [] => ((List.range xs.length).reverse.map fun j => Operation.remove ⟨[toString (i + j)]⟩).toArray
  | [], ys => (((List.range ys.length).zip ys).map fun (j, y) => Operation.add ⟨[toString (i + j)]⟩ y).toArray

end

mutual

def Value.mergePatch (target : Value) : Value → Value
  | .table ps => Value.tableOf (mergeMembers (match target with | .table ms => ms.toList | _ => []) ps)
  | patch => patch

def mergeMembers {lo : Option String} (ms : List (String × Value)) : Members lo → List (String × Value)
  | .nil => ms
  | .cons k _ .null rest => mergeMembers (ms.filter (·.1 != k)) rest
  | .cons k _ v rest =>
    mergeMembers ((k, Value.mergePatch ((ms.lookup k).getD .null) v) :: ms.filter (·.1 != k)) rest

end

end ExactJSON
