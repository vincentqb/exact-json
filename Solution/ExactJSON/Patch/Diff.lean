module

public import ExactJSON.Patch.Spec

/-!
The diff of two values: the patch that makes the first the second, by their structure, which is the canonical diff
that the spec states (`Value.diffSpec`). Two tables give, for each key of the first in key order, the diff of the two
members, below the key, or a `remove` of the key when the second lacks it; then an `add` for each member of the
second whose key the first lacks, in key order. Two arrays give the diff of their items, below each index, up to the
shorter length, then a `remove` for each further item of the first, from the highest index down, or an `add` for each
further item of the second, in increasing order. Equal values give nothing, and any other two values the second in
place of the first.

The tables' members are merged in key order, as both tables hold them, so each member is visited once, and the members
of the second that the first lacks are collected as the merge passes them, to be added at the end; and each part of
the values is visited once, so the diff takes time linear in the sizes of the values and of the patch.
-/

@[expose] public section

namespace ExactJSON

namespace Value

/-- The diff of two values that hold no parts to diff: nothing when they are the same, and else the second in
place of the first. -/
def leafDiff (a b : Value) : List Operation := if a = b then [] else [.replace ⟨[]⟩ b]

/-- An `add` of each item of `ys` at its index, the first at `i`, in increasing order. -/
def addItems : Nat → List Value → List Operation
  | _, [] => []
  | i, y :: ys => .add ⟨[toString i]⟩ y :: addItems (i + 1) ys

/-- A `remove` of each of the `n` items from the index `i` on, from the highest index down. -/
def removeItems (i : Nat) : Nat → List Operation
  | 0 => []
  | n + 1 => .remove ⟨[toString (i + n)]⟩ :: removeItems i n

/-- The diff at the member of the key `k` of the first table, whose diff with a value is `d`, and at the members `ns`
of the second table from the key `k` on: the diff at `k`, below it, when `ns` has the key `k`, and else a `remove` of
it; then `rest`, the diff at the first table's members after `k`, of the members of `ns` left. With the operations
come the members of `ns` whose keys the first table lacks, in key order, which the diff adds at its end. -/
def diffMember (k : String) (d : Value → List Operation)
    (rest : List (String × Value) → List Operation × List (String × Value)) :
    List (String × Value) → List Operation × List (String × Value)
  | [] => let r := rest []; (.remove ⟨[k]⟩ :: r.1, r.2)
  | (l, v) :: ns =>
    if k < l then let r := rest ((l, v) :: ns); (.remove ⟨[k]⟩ :: r.1, r.2)
    else if l < k then let r := diffMember k d rest ns; (r.1, (l, v) :: r.2)
    else let r := rest ns; ((d v).map (·.under ⟨[k]⟩) ++ r.1, r.2)

mutual

/-- The diff of `a` and `b`, as a list of operations. -/
def diffList : Value → Value → List Operation
  | .array ⟨xs⟩, .array ⟨ys⟩ => diffItems 0 xs ys
  | .table ms, .table ns => let r := diffMembers ms ns.toList; r.1 ++ r.2.map fun m => .add ⟨[m.1]⟩ m.2
  | a, b => leafDiff a b

/-- The diff of the items `xs` and `ys`, the first of each at the index `i`. -/
def diffItems : Nat → List Value → List Value → List Operation
  | i, x :: xs, y :: ys => (diffList x y).map (·.under ⟨[toString i]⟩) ++ diffItems (i + 1) xs ys
  | i, [], ys => addItems i ys
  | i, _ :: xs, [] => removeItems i (xs.length + 1)

/-- The diff at the members `ms` of a table and `ns` of another, both in key order: the operations at the keys of
`ms`, and the members of `ns` whose keys `ms` lacks. -/
def diffMembers {lo : Option String} : Members lo → List (String × Value) → List Operation × List (String × Value)
  | .nil, ns => ([], ns)
  | .cons k _ u ms, ns => diffMember k (diffList u) (diffMembers ms) ns

end

/-- The diff of `a` and `b`: the patch that makes `a` into `b`, by their structure. -/
def diff (a b : Value) : Array Operation := (a.diffList b).toArray

end Value

end ExactJSON
