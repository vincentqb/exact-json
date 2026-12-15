module

public import Std.Data.ExtTreeMap
public import ExactJSON.Digits

public section

namespace ExactJSON

universe u

/-- The number `mantissa * 10 ^ exponent`, in normal form (`Decimal.Normal`): a mantissa other than zero ends in a
digit other than zero, and zero has exponent 0. So each number has one decimal, and zero has no sign. -/
structure Decimal where
  mantissa : Int
  exponent : Int
  normal : Decimal.Normal mantissa.natAbs exponent := by decide
  deriving DecidableEq, Repr

instance : Inhabited Decimal := ⟨⟨0, 0, by decide⟩⟩

namespace Decimal

/-- Whether the decimal is below zero. -/
@[expose] def negative (d : Decimal) : Bool := decide (d.mantissa < 0)

/-- The digits of the decimal's mantissa, without its sign. -/
@[expose] def digits (d : Decimal) : Nat := d.mantissa.natAbs

/-- The decimal of the number `m * 10 ^ q`. -/
@[expose] def normalize (m : Int) (q : Int) : Decimal :=
  if h : m = 0 then ⟨0, 0, by decide⟩
  else
    ⟨if m < 0 then -((strip m.natAbs q).1 : Int) else (strip m.natAbs q).1, (strip m.natAbs q).2, by
      have hs := strip_normal m.natAbs q (Int.natAbs_pos.mpr h)
      split <;> simpa using hs⟩

end Decimal

mutual

inductive Value where
  | null
  | string (s : String)
  | integer (n : Int)
  | decimal (d : Decimal)
  | boolean (b : Bool)
  | array (items : Array Value)
  | table (members : Members none)

/-- The members of a table, their keys strictly increasing in code points, each above `lo` when `lo` is a key. So a
table holds each key once, in key order, by construction, as a decimal is in normal form by construction. -/
inductive Members : Option String → Type where
  | nil {lo : Option String} : Members lo
  | cons {lo : Option String} (key : String) (above : lo.all (· < key) = true) (value : Value)
      (rest : Members (some key)) : Members lo

end

deriving instance Repr for Value, Members

instance : Inhabited Value := ⟨.null⟩

namespace Members

/-- The members, in key order. -/
@[expose] def toList {lo : Option String} : Members lo → List (String × Value)
  | .nil => []
  | .cons key _ value rest => (key, value) :: rest.toList

/-- The members of `ms` whose keys increase from `lo` on: each one whose key is above the last one kept. -/
@[expose] def ofSorted : (lo : Option String) → List (String × Value) → Members lo
  | _, [] => .nil
  | lo, (key, value) :: rest =>
    if h : lo.all (· < key) = true then .cons key h value (ofSorted (some key) rest) else ofSorted lo rest

theorem ofSorted_toList : ∀ {lo : Option String} (ms : Members lo), ofSorted lo ms.toList = ms
  | _, .nil => rfl
  | _, .cons k h v rest => by simp only [toList, ofSorted, h, dite_true, ofSorted_toList rest]

/-- The members of `l` that `ofSorted cur` keeps, the last first, before `acc`. -/
private def keptRev (cur : Option String) (acc : List (String × Value)) :
    List (String × Value) → List (String × Value)
  | [] => acc
  | (key, value) :: rest =>
    if cur.all (· < key) then keptRev (some key) ((key, value) :: acc) rest else keptRev cur acc rest

/-- The keys of `l` decrease, from below `key` down to above `lo`. -/
private def Below (lo : Option String) (key : String) : List (String × Value) → Prop
  | [] => lo.all (· < key) = true
  | (k, _) :: rest => k < key ∧ Below lo k rest

/-- The members of `rest`, given the greatest first, then `key` with `value`, then those of `acc`, as a table above
`lo`: built from `key` down, each member's bound the key of the next one in `rest`. -/
private def buildFrom (lo : Option String) (key : String) (value : Value) (acc : Members (some key)) :
    (rest : List (String × Value)) → Below lo key rest → Members lo
  | [], h => .cons key h value acc
  | (k, v) :: rest, h => buildFrom lo k v (.cons key (by simpa using h.1) value acc) rest h.2

/-- `acc` holds members that `ofSorted lo` keeps, the last first, and `cur` is the bound after them: the last key
kept, or `lo` before any. -/
private def Kept (lo cur : Option String) : List (String × Value) → Prop
  | [] => cur = lo
  | (k, _) :: rest => cur = some k ∧ Below lo k rest

private theorem below_keptRev (lo : Option String) :
    ∀ (l : List (String × Value)) (cur : Option String) (acc : List (String × Value)), Kept lo cur acc →
      ∀ {key : String} {value : Value} {rest : List (String × Value)},
        keptRev cur acc l = (key, value) :: rest → Below lo key rest
  | [], cur, acc, hk, key, value, rest, h => by
    simp only [keptRev] at h
    subst h
    exact hk.2
  | (k, v) :: l, cur, acc, hk, key, value, rest, h => by
    simp only [keptRev] at h
    split at h
    · rename_i hc
      refine below_keptRev lo l (some k) ((k, v) :: acc) ⟨rfl, ?_⟩ h
      match acc, hk with
      | [], hk => show lo.all (· < k) = true; rw [← hk]; exact hc
      | (k₀, v₀) :: r, hk =>
        obtain ⟨rfl, hr⟩ := hk
        exact ⟨by simpa using hc, hr⟩
    · exact below_keptRev lo l cur acc hk h

/-- `ofSorted`, by loops: the members that it keeps, the last first, then their table, built from the last. -/
def ofSortedTR (lo : Option String) (l : List (String × Value)) : Members lo :=
  match h : keptRev lo [] l with
  | [] => .nil
  | (key, value) :: rest => buildFrom lo key value .nil rest (below_keptRev lo l lo [] rfl h)

private theorem toList_buildFrom (lo : Option String) :
    ∀ (key : String) (value : Value) (acc : Members (some key)) (rest : List (String × Value))
      (h : Below lo key rest), (buildFrom lo key value acc rest h).toList = rest.reverse ++ (key, value) :: acc.toList
  | _, _, _, [], _ => rfl
  | key, value, acc, (k, v) :: rest, h => by
    rw [buildFrom, toList_buildFrom lo k v _ rest h.2]
    simp [toList]

private theorem reverse_keptRev :
    ∀ (l : List (String × Value)) (cur : Option String) (acc : List (String × Value)),
      (keptRev cur acc l).reverse = acc.reverse ++ (ofSorted cur l).toList
  | [], _, _ => by simp [keptRev, ofSorted, toList]
  | (k, v) :: l, cur, acc => by
    by_cases hc : cur.all (· < k) = true
    · simp only [keptRev, ofSorted, hc, ite_true, dite_true, reverse_keptRev l (some k) ((k, v) :: acc), toList]
      simp
    · simp only [keptRev, ofSorted, hc, Bool.false_eq_true, ite_false, dite_false, reverse_keptRev l cur acc]

private theorem toList_ofSortedTR (lo : Option String) (l : List (String × Value)) :
    (ofSortedTR lo l).toList = (ofSorted lo l).toList := by
  have hr := reverse_keptRev l lo []
  unfold ofSortedTR
  split
  · next h =>
    rw [h] at hr
    simpa [toList] using hr
  · next key value rest h =>
    rw [h] at hr
    rw [toList_buildFrom]
    simpa [toList] using hr

@[csimp] theorem ofSorted_eq_ofSortedTR : @ofSorted = @ofSortedTR := by
  funext lo l
  rw [← ofSorted_toList (ofSortedTR lo l), toList_ofSortedTR, ofSorted_toList]

/-- The members, each value replaced by `f` of it. -/
@[expose] def map (f : Value → Value) {lo : Option String} : Members lo → Members lo
  | .nil => .nil
  | .cons key h value rest => .cons key h (f value) (rest.map f)

end Members

/-- The table of the members `ms` in key order, the first of those with a key kept. -/
@[expose] def Value.tableOf (ms : List (String × Value)) : Value :=
  .table (Members.ofSorted none (ms.mergeSort fun a b => decide (a.1 ≤ b.1)))

@[expose] def Value.get? (v : Value) (key : String) : Option Value :=
  match v with
  | .table members => members.toList.lookup key
  | _ => none

mutual

@[expose] def Value.depth : Value → Nat
  | .array ⟨items⟩ => itemsDepth items + 1
  | .table members => membersDepth members + 1
  | _ => 0

@[expose] def itemsDepth : List Value → Nat
  | [] => 0
  | v :: rest => max v.depth (itemsDepth rest)

@[expose] def membersDepth {lo : Option String} : Members lo → Nat
  | .nil => 0
  | .cons _ _ v rest => max v.depth (membersDepth rest)

end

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
  | table {ms ns : Members none} : MembersPart ms.toList ns.toList → Value.Part (.table ms) (.table ns)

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

@[expose] def Value.keepWith (keys : List (String × (Value → Value))) : Value → Value
  | .table members =>
    .table (Members.ofSorted none (members.toList.filterMap fun (k, v) => (List.lookup k keys).map fun f => (k, f v)))
  | v => v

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

/-- A reader of bytes: its state at its start and after each byte, or why no text goes on with that byte; and, at
the end, what the bytes read as, or why they read as nothing. `feed` takes a chunk of bytes at once, as `step`
takes them one at a time (`feed_eq`). -/
structure ByteReader (ε : Type v) (β : Type w) : Type (max (u + 1) v w) where
  State : Type u
  start : State
  step : State → UInt8 → Except ε State
  feed : State → ByteArray → Except ε State := fun s b => b.data.toList.foldlM step s
  finish : State → Except ε β
  feed_eq : ∀ s b, feed s b = b.data.toList.foldlM step s := by intros; rfl

/-- A reader of a stream of parts, as JSON Lines and JSON text sequences frame texts: its state at its start and
after each byte, with what a part yields when that byte ends it; and, at the end, what the bytes after the last part
yield, if anything. `feed` takes a chunk of bytes at once, as `step` takes them one at a time (`feed_eq`). -/
structure FramedReader (ε : Type v) (β : Type w) : Type (max (u + 1) v w) where
  State : Type u
  start : State
  step : State → UInt8 → State × Option (Except ε β)
  feed : State → ByteArray → State × Array (Except ε β) := fun s b =>
    let r := FramedReader.outputs step s b.data.toList
    (r.1, r.2.toArray)
  finish : State → Option (Except ε β)
  feed_eq : ∀ s b, feed s b = let r := FramedReader.outputs step s b.data.toList; (r.1, r.2.toArray) := by intros; rfl

/-- What the reader reads from all of `b`: its steps on the bytes from its start, taken at once by its feed, then
its finish. -/
@[expose] def ByteReader.run {ε : Type v} {β : Type w} (r : ByteReader.{u} ε β) (b : ByteArray) : Except ε β :=
  (r.feed r.start b).bind r.finish

/-- What the reader yields from all of `b`: its outputs on the bytes from its start, taken at once by its feed,
then what its finish yields. -/
@[expose] def FramedReader.run {ε : Type v} {β : Type w} (r : FramedReader.{u} ε β) (b : ByteArray) :
    Array (Except ε β) :=
  let fed := r.feed r.start b
  fed.2 ++ (r.finish fed.1).toArray

end ExactJSON
