module

public import ExactJSON.Equality

@[expose] public section

namespace ExactJSON

/-- A JSON Pointer (RFC 6901): its reference tokens, each unescaped, from the root down. -/
structure Pointer where
  tokens : List String
  deriving DecidableEq, Repr, Inhabited

namespace Pointer

/-- A reference token as a pointer's text writes it: `~` as `~0` and `/` as `~1`, every other character as it is. -/
def escape (t : String) : String :=
  String.join (t.toList.map fun c => if c = '~' then "~0" else if c = '/' then "~1" else c.toString)

/-- The text of a pointer (RFC 6901, section 3): each of its tokens, escaped, after a `/`. -/
def text (p : Pointer) : String := String.join (p.tokens.map fun t => "/" ++ escape t)

end Pointer

/-- The index that a reference token names in an array (RFC 6901, section 4): `0`, or digits that do not begin with
`0`. -/
def arrayIndex? (t : String) : Option Nat :=
  match t.toList with
  | ['0'] => some 0
  | c :: cs =>
    if '1' ≤ c ∧ c ≤ '9' ∧ cs.all Char.isDigit then
      some ((c :: cs).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
    else none
  | [] => none

namespace Value

/-- The part of `v` at the token `t`: a table's member with the key `t`, or an array's item at the index that `t`
names. -/
def child? (v : Value) (t : String) : Option Value :=
  match v with
  | .table _ => v.get? t
  | .array items => (arrayIndex? t).bind (items[·]?)
  | _ => none

/-- The part of `v` that the pointer `p` points to (RFC 6901, section 4), if any. -/
def at? (v : Value) (p : Pointer) : Option Value := p.tokens.foldlM child? v

/-- What `add` makes of the container `c` with `x` at the token `t` (RFC 6902, section 4.1): a table holds `x` at
the key `t`, in place of what it held there, if anything; an array takes `x` in at the index that `t` names, at most
its size, or at its end for `-`. -/
def addAt? (c : Value) (t : String) (x : Value) : Option Value :=
  match c with
  | .table ms => some (tableOf ((t, x) :: ms.toList))
  | .array items =>
    if t = "-" then some (.array (items.push x))
    else (arrayIndex? t).bind fun i =>
      if i ≤ items.size then some (.array ⟨items.toList.take i ++ x :: items.toList.drop i⟩) else none
  | _ => none

/-- What `remove` makes of the container `c` at the token `t` (RFC 6902, section 4.2): a table without its member
with the key `t`, or an array without its item at the index that `t` names, which must be there. -/
def removeAt? (c : Value) (t : String) : Option Value :=
  match c with
  | .table ms =>
    if (c.get? t).isSome then some (.table (Members.ofSorted none (ms.toList.filter (·.1 != t)))) else none
  | .array items => (arrayIndex? t).bind fun i =>
    if i < items.size then some (.array ⟨items.toList.eraseIdx i⟩) else none
  | _ => none

/-- What `replace` makes of the container `c` with `x` at the token `t` (RFC 6902, section 4.3): `x` in place of
the member with the key `t`, or of the item at the index that `t` names, which must be there. -/
def replaceAt? (c : Value) (t : String) (x : Value) : Option Value :=
  match c with
  | .table ms => if (c.get? t).isSome then some (tableOf ((t, x) :: ms.toList)) else none
  | .array items => (arrayIndex? t).bind fun i =>
    if i < items.size then some (.array ⟨items.toList.set i x⟩) else none
  | _ => none

/-- `v` with the container that holds the place of the tokens `ts` changed by `f` at their last token, and each
container above it holding what `f` makes of the one below; nothing when no container holds that place. -/
def editAt? (f : Value → String → Option Value) : Value → List String → Option Value
  | _, [] => none
  | v, [t] => f v t
  | v, t :: ts => do
    let c ← v.child? t
    let c' ← editAt? f c ts
    v.replaceAt? t c'

/-- `v` with `x` added at the place that `p` points to (RFC 6902, section 4.1); `x` itself when `p` is the root. -/
def add? (v : Value) (p : Pointer) (x : Value) : Option Value :=
  match p.tokens with
  | [] => some x
  | ts => editAt? (fun c t => c.addAt? t x) v ts

/-- `v` without the part that `p` points to (RFC 6902, section 4.2); nothing when `p` is the root, as no value would
remain. -/
def remove? (v : Value) (p : Pointer) : Option Value := editAt? removeAt? v p.tokens

/-- `v` with `x` in place of the part that `p` points to, which must be there (RFC 6902, section 4.3); `x` itself
when `p` is the root. -/
def replace? (v : Value) (p : Pointer) (x : Value) : Option Value :=
  match p.tokens with
  | [] => some x
  | ts => editAt? (fun c t => c.replaceAt? t x) v ts

end Value

/-- An operation of a JSON Patch (RFC 6902, section 4). -/
inductive Operation where
  | add (path : Pointer) (value : Value)
  | remove (path : Pointer)
  | replace (path : Pointer) (value : Value)
  | move (source path : Pointer)
  | copy (source path : Pointer)
  | test (path : Pointer) (value : Value)
  deriving DecidableEq, Repr

namespace Operation

/-- What the operation makes of `v` (RFC 6902, sections 4.1 to 4.6), or nothing when it fails. `move` takes the part
at its source away and adds it at its path, and fails when its source is above its path; moving a part to its own
place leaves `v` as it is. `test` succeeds when the part at its path is its value, by `Value` equality. -/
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

/-- The operation done at the place that `p` points to: its pointers each below `p`. -/
def under (p : Pointer) : Operation → Operation
  | .add q x => .add ⟨p.tokens ++ q.tokens⟩ x
  | .remove q => .remove ⟨p.tokens ++ q.tokens⟩
  | .replace q x => .replace ⟨p.tokens ++ q.tokens⟩ x
  | .move f q => .move ⟨p.tokens ++ f.tokens⟩ ⟨p.tokens ++ q.tokens⟩
  | .copy f q => .copy ⟨p.tokens ++ f.tokens⟩ ⟨p.tokens ++ q.tokens⟩
  | .test q x => .test ⟨p.tokens ++ q.tokens⟩ x

/-- How an operation is written (RFC 6902, section 4): a table of its `op`, its `path`, and its `from` or `value`
when it has one, each pointer as its text. -/
def toValue : Operation → Value
  | .add p x => Value.tableOf [("op", .string "add"), ("path", .string p.text), ("value", x)]
  | .remove p => Value.tableOf [("op", .string "remove"), ("path", .string p.text)]
  | .replace p x => Value.tableOf [("op", .string "replace"), ("path", .string p.text), ("value", x)]
  | .move f p => Value.tableOf [("from", .string f.text), ("op", .string "move"), ("path", .string p.text)]
  | .copy f p => Value.tableOf [("from", .string f.text), ("op", .string "copy"), ("path", .string p.text)]
  | .test p x => Value.tableOf [("op", .string "test"), ("path", .string p.text), ("value", x)]

/-- The part of a value that an operation is read from (RFC 6902, section 4): of a table, its `op` and `path`
members, and its `value` or `from` member when its `op` takes one, each whole; the members that its `op` does not
take are left out, as RFC 6902 ignores them. -/
def view (w : Value) : Value :=
  let takes : List String := match w.get? "op" with
    | some (.string "add") | some (.string "replace") | some (.string "test") => ["value"]
    | some (.string "move") | some (.string "copy") => ["from"]
    | _ => []
  Value.keepWith ((["op", "path"] ++ takes).map fun k => (k, id)) w

end Operation

instance : ToValue Operation := ⟨Operation.toValue⟩

/-- A JSON Patch (RFC 6902, section 3) applied to `v`: its operations in turn, each to what the one before made; nothing
when any of them fails, so a patch applies whole or not at all (section 5). -/
def Value.patch (v : Value) (ops : Array Operation) : Option Value := ops.foldlM (fun v op => op.apply v) v

mutual

/-- The canonical diff from `a` to `b`, which `Value.diff` is: for two tables, for each member of the first in key
order, the diff of what its key holds in each, below the key, or its removal when the second lacks the key, then the
addition of each member of the second whose key the first lacks, in key order; for two arrays, the diff of the items
at each index that both have, below the index, then the removal of each further item of the first, from the highest
index down, or the addition of each further item of the second at its index, in increasing order; for any other two
values, nothing when they are equal, and else the second in place of the whole first. -/
def Value.diffSpec : Value → Value → Array Operation
  | .table ms, .table ns =>
    membersDiff ms ns ++
      ((ns.toList.filter fun m => ((Value.table ms).get? m.1).isNone).map fun m => Operation.add ⟨[m.1]⟩ m.2).toArray
  | .array ⟨xs⟩, .array ⟨ys⟩ => itemsDiff 0 xs ys
  | a, b => if a = b then #[] else #[.replace ⟨[]⟩ b]

/-- For each member of the first table, from `ms` on, the diff of what its key holds in the first and in the second,
whose members are `ns`, below the key; or its removal when the second lacks the key. -/
def membersDiff {lo : Option String} : Members lo → Members none → Array Operation
  | .nil, _ => #[]
  | .cons k _ x rest, ns =>
    (match (Value.table ns).get? k with
      | some y => (Value.diffSpec x y).map (·.under ⟨[k]⟩)
      | none => #[.remove ⟨[k]⟩]) ++ membersDiff rest ns

/-- The diff of the items `xs` of one array and `ys` of another, the first of each at the index `i`. -/
def itemsDiff (i : Nat) : List Value → List Value → Array Operation
  | x :: xs, y :: ys => (Value.diffSpec x y).map (·.under ⟨[toString i]⟩) ++ itemsDiff (i + 1) xs ys
  | xs, [] => ((List.range xs.length).reverse.map fun j => Operation.remove ⟨[toString (i + j)]⟩).toArray
  | [], ys => (((List.range ys.length).zip ys).map fun (j, y) => Operation.add ⟨[toString (i + j)]⟩ y).toArray

end

mutual

/-- RFC 7396's MergePatch of `target` by `patch` (section 2): a patch that is a table makes a table of the target's
members, none when the target is not a table, with each of its own members merged in turn; any other patch is the
result whole. -/
def Value.mergePatch (target : Value) : Value → Value
  | .table ps => Value.tableOf (mergeMembers (match target with | .table ms => ms.toList | _ => []) ps)
  | patch => patch

/-- The members `ms` with the members of a patch merged in turn (RFC 7396, section 2): a member whose value is null
removes the member with its key, if any; any other sets its key to the merge patch, by its value, of what the key
held, null when it held nothing. -/
def mergeMembers {lo : Option String} (ms : List (String × Value)) : Members lo → List (String × Value)
  | .nil => ms
  | .cons k _ .null rest => mergeMembers (ms.filter (·.1 != k)) rest
  | .cons k _ v rest =>
    mergeMembers ((k, Value.mergePatch ((ms.lookup k).getD .null) v) :: ms.filter (·.1 != k)) rest

end

end ExactJSON
