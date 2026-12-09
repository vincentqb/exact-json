module

public import ExactJSONPatch.Spec

/-!
The diff of two values: the patch that makes the first the second, by their structure. Two tables give, in the key
order of the union of their keys, a `remove` for each key only in the first, an `add` for each key only in the second,
and the diff of the two members, below the key, for each key in both. Two arrays give the diff of their items, below
each index, up to the shorter length, then a `remove` for each further item of the first, from the highest index down,
or an `add` for each further item of the second, in increasing order. Equal values give nothing, and any other two
values the second in place of the first.

The tables' members are merged in key order, as both tables hold them, so each member is visited once; and each part
of the values once, so the diff takes time linear in the sizes of the values and of the patch.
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
of the second table from the key `k` on: an `add` of each member of `ns` whose key is below `k`, then the diff at `k`,
below it, when `ns` has the key `k`, and else a `remove` of it; then `rest`, the diff at the first table's members
after `k`, of the members of `ns` left. -/
def diffMember (k : String) (d : Value → List Operation) (rest : List (String × Value) → List Operation) :
    List (String × Value) → List Operation
  | [] => .remove ⟨[k]⟩ :: rest []
  | (l, v) :: ns =>
    if k < l then .remove ⟨[k]⟩ :: rest ((l, v) :: ns)
    else if l < k then .add ⟨[l]⟩ v :: diffMember k d rest ns
    else (d v).map (·.under ⟨[k]⟩) ++ rest ns

mutual

/-- The diff of `a` and `b`, as a list of operations. -/
def diffList : Value → Value → List Operation
  | .array ⟨xs⟩, .array ⟨ys⟩ => diffItems 0 xs ys
  | .table ms, .table ns => diffMembers ms ns.toList
  | a, b => leafDiff a b

/-- The diff of the items `xs` and `ys`, the first of each at the index `i`. -/
def diffItems : Nat → List Value → List Value → List Operation
  | i, x :: xs, y :: ys => (diffList x y).map (·.under ⟨[toString i]⟩) ++ diffItems (i + 1) xs ys
  | i, [], ys => addItems i ys
  | i, _ :: xs, [] => removeItems i (xs.length + 1)

/-- The diff of the members `ms` of a table and `ns` of another, both in key order. -/
def diffMembers {lo : Option String} : Members lo → List (String × Value) → List Operation
  | .nil, ns => ns.map fun m => .add ⟨[m.1]⟩ m.2
  | .cons k _ u ms, ns => diffMember k (diffList u) (diffMembers ms) ns

end

/-- The diff of `a` and `b`: the patch that makes `a` into `b`, by their structure. -/
def diff (a b : Value) : Array Operation := (a.diffList b).toArray

end Value

end ExactJSON
