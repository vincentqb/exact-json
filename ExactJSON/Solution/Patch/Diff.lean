module

public import ExactJSON.Patch.Spec

@[expose] public section

namespace ExactJSON

namespace Value

def leafDiff (a b : Value) : List Operation := if a = b then [] else [.replace ⟨[]⟩ b]

def addItems : Nat → List Value → List Operation
  | _, [] => []
  | i, y :: ys => .add ⟨[toString i]⟩ y :: addItems (i + 1) ys

def removeItems (i : Nat) : Nat → List Operation
  | 0 => []
  | n + 1 => .remove ⟨[toString (i + n)]⟩ :: removeItems i n

def diffMember (k : String) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) :
    List (String × Value) → List Operation × List (String × Value)
  | [] => let r := rest []; (.remove ⟨[k]⟩ :: r.1, r.2)
  | (l, v) :: ns =>
    if k < l then let r := rest ((l, v) :: ns); (.remove ⟨[k]⟩ :: r.1, r.2)
    else if l < k then let r := diffMember k d rest ns; (r.1, (l, v) :: r.2)
    else let r := rest ns; ((d v).map (·.under ⟨[k]⟩) ++ r.1, r.2)

mutual

def diffList : Value → Value → List Operation
  | .array ⟨xs⟩, .array ⟨ys⟩ => diffItems 0 xs ys
  | .table ms, .table ns => let r := diffMembers ms ns.toList; r.1 ++ r.2.map fun m => .add ⟨[m.1]⟩ m.2
  | a, b => leafDiff a b

def diffItems : Nat → List Value → List Value → List Operation
  | i, x :: xs, y :: ys => (diffList x y).map (·.under ⟨[toString i]⟩) ++ diffItems (i + 1) xs ys
  | i, [], ys => addItems i ys
  | i, _ :: xs, [] => removeItems i (xs.length + 1)

def diffMembers {lo : Option String} : Members lo → List (String × Value) → List Operation × List (String × Value)
  | .nil, ns => ([], ns)
  | .cons k _ u ms, ns => diffMember k (diffList u) (diffMembers ms) ns

end

def diff (a b : Value) : Array Operation := (a.diffList b).toArray

end Value

end ExactJSON
