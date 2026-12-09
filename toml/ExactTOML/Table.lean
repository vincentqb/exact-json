module

public import ExactTOML.Grammar

/-!
The tables that the reader builds: a `Node` of `ExactTOML.Grammar`, but with the members of each table in an array, in
the order they came, and indexed by key in an `ExtTreeMap`, so that a key is found in time logarithmic in the number
of members rather than linear. Each operation of `build` has a counterpart here, which fails where it fails and
otherwise builds the node that it builds (`ExactTOML.TableLaws`), and says why when it fails.
-/

@[expose] public section

namespace ExactJSON.TOML

/-- The position of each key among a table's members. -/
abbrev Index := Std.ExtTreeMap String Nat compare

/-- A table or an array of tables as the reader builds it, or a value: as a `Node`, with each table's members indexed
by key. -/
inductive Tree where
  | value (v : Value)
  | table (kind : Kind) (members : Array (String × Tree)) (index : Index)
  /-- An array of tables, its elements newest first. -/
  | tables (elements : List (Array (String × Tree) × Index))

/-- What a node is, as an error names it. -/
inductive Clash where
  /-- A value, which nothing extends. -/
  | value
  /-- An inline table. -/
  | inlineTable
  /-- An array. -/
  | array
  /-- A table that a header made for a table under it. -/
  | implicit
  /-- A table that a header defined. -/
  | header
  /-- A table that dotted keys made. -/
  | dotted
  /-- An array of tables. -/
  | tables
  deriving DecidableEq

/-- Why the expressions do not build a table, at the name of a key with `rest` names after it (that name included). -/
structure Why where
  rest : Nat
  clash : Clash
  /-- Whether the name is the key's last, so that the expression defines what it names. -/
  defines : Bool := false
  deriving DecidableEq

/-- What a node is. -/
def Tree.clash : Tree → Clash
  | .value (.table _) => .inlineTable
  | .value (.array _) => .array
  | .value _ => .value
  | .table .implicit _ _ => .implicit
  | .table .header _ _ => .header
  | .table (.dotted _) _ _ => .dotted
  | .tables _ => .tables

/-- The members and index of a table. -/
abbrev Members : Type := Array (String × Tree) × Index

/-! ### The node a tree stands for -/

mutual

/-- The node that a tree stands for. -/
def Tree.abs : Tree → Node
  | .value v => .value v
  | .table kind ⟨ms⟩ _ => .table kind (absMembers ms)
  | .tables es => .tables (absElements es)

/-- The members that the members of a tree stand for. -/
def absMembers : List (String × Tree) → List (String × Node)
  | [] => []
  | (k, t) :: rest => (k, t.abs) :: absMembers rest

/-- The elements that the elements of an array of tables stand for. -/
def absElements : List Members → List (List (String × Node))
  | [] => []
  | (⟨ms⟩, _) :: rest => absMembers ms :: absElements rest

end

/-! ### The operations of `build` -/

/-- The members `ms` with the one at `i` replaced by what `f` makes of it, unless `f` fails. `Array.modifyM` takes the
member out of the array while `f` runs, so that neither is shared and both are updated in place. -/
abbrev modifyAt (ms : Array (String × Tree)) (i : Nat) (f : String × Tree → Except Why (String × Tree)) :
    Except Why (Array (String × Tree)) :=
  ms.modifyM i f

/-- `put n` on the members `ms` with index `ix`. -/
def tput (n : Nat) (ms : Array (String × Tree)) (ix : Index) : List String → Value → Except Why Members
  | [], _ => .error ⟨0, .value, false⟩
  | [k], v =>
    match ix[k]? with
    | some i => .error ⟨1, (ms[i]?.map (·.2.clash)).getD .value, true⟩
    | none => let i := ms.size; .ok (ms.push (k, .value v), ix.insert k i)
  | k :: ks, v =>
    match ix[k]? with
    | none =>
      match tput n #[] ∅ ks v with
      | .ok (inner, iix) => let i := ms.size; .ok (ms.push (k, .table (.dotted n) inner iix), ix.insert k i)
      | .error e => .error e
    | some i =>
      match modifyAt ms i (fun (key, t) =>
          match t with
          | .table (.dotted m) inner iix =>
            if m = n then
              match tput n inner iix ks v with
              | .ok (inner', iix') => .ok (key, .table (.dotted n) inner' iix')
              | .error e => .error e
            else .error ⟨(k :: ks).length, .dotted, false⟩
          | t => .error ⟨(k :: ks).length, t.clash, false⟩) with
      | .ok ms' => .ok (ms', ix)
      | .error e => .error e

/-- `within f` on the members `ms` with index `ix`. -/
def twithin (f : Array (String × Tree) → Index → Except Why Members) :
    List String → Array (String × Tree) → Index → Except Why Members
  | [], ms, ix => f ms ix
  | k :: ks, ms, ix =>
    match ix[k]? with
    | none => .error ⟨(k :: ks).length, .value, false⟩
    | some i =>
      match modifyAt ms i (fun (key, t) =>
          match t with
          | .table kind inner iix =>
            match twithin f ks inner iix with
            | .ok (inner', iix') => .ok (key, .table kind inner' iix')
            | .error e => .error e
          | .tables ((newest, nix) :: older) =>
            match twithin f ks newest nix with
            | .ok r => .ok (key, .tables (r :: older))
            | .error e => .error e
          | t => .error ⟨(k :: ks).length, t.clash, false⟩) with
      | .ok ms' => .ok (ms', ix)
      | .error e => .error e

/-- `underHeader f` on the members `ms` with index `ix`. -/
def tunderHeader (f : String → Array (String × Tree) → Index → Except Why Members) :
    List String → Array (String × Tree) → Index → Except Why Members
  | [], _, _ => .error ⟨0, .value, false⟩
  | [k], ms, ix => f k ms ix
  | k :: ks, ms, ix =>
    match ix[k]? with
    | none =>
      match tunderHeader f ks #[] ∅ with
      | .ok (inner, iix) => let i := ms.size; .ok (ms.push (k, .table .implicit inner iix), ix.insert k i)
      | .error e => .error e
    | some i =>
      match modifyAt ms i (fun (key, t) =>
          match t with
          | .table kind inner iix =>
            match tunderHeader f ks inner iix with
            | .ok (inner', iix') => .ok (key, .table kind inner' iix')
            | .error e => .error e
          | .tables ((newest, nix) :: older) =>
            match tunderHeader f ks newest nix with
            | .ok r => .ok (key, .tables (r :: older))
            | .error e => .error e
          | t => .error ⟨(k :: ks).length, t.clash, false⟩) with
      | .ok ms' => .ok (ms', ix)
      | .error e => .error e

/-- `defineTable k` on the members `ms` with index `ix`. -/
def tdefine (k : String) (ms : Array (String × Tree)) (ix : Index) : Except Why Members :=
  match ix[k]? with
  | none => let i := ms.size; .ok (ms.push (k, .table .header #[] ∅), ix.insert k i)
  | some i =>
    match modifyAt ms i (fun (key, t) =>
        match t with
        | .table .implicit inner iix => .ok (key, .table .header inner iix)
        | t => .error ⟨1, t.clash, true⟩) with
    | .ok ms' => .ok (ms', ix)
    | .error e => .error e

/-- `appendTable k` on the members `ms` with index `ix`. -/
def tappend (k : String) (ms : Array (String × Tree)) (ix : Index) : Except Why Members :=
  match ix[k]? with
  | none => let i := ms.size; .ok (ms.push (k, .tables [(#[], ∅)]), ix.insert k i)
  | some i =>
    match modifyAt ms i (fun (key, t) =>
        match t with
        | .tables es => .ok (key, .tables ((#[], ∅) :: es))
        | t => .error ⟨1, t.clash, true⟩) with
    | .ok ms' => .ok (ms', ix)
    | .error e => .error e

/-- How many tables and arrays of tables the names `ks` go through from the members `ms`, an array of tables
counting twice, as it holds its element; 0 from a name that names neither. -/
def pathDepth : List String → List (String × Node) → Nat
  | [], _ => 0
  | k :: ks, ms =>
    match ms.lookup k with
    | some (.table _ inner) => pathDepth ks inner + 1
    | some (.tables (newest :: _)) => pathDepth ks newest + 2
    | _ => 0

/-- `pathDepth` on the members `ms` with index `ix`. -/
def tpathDepth : List String → Array (String × Tree) → Index → Nat
  | [], _, _ => 0
  | k :: ks, ms, ix =>
    match ix[k]?.bind (ms[·]?) with
    | some (_, .table _ inner iix) => tpathDepth ks inner iix + 1
    | some (_, .tables ((newest, nix) :: _)) => tpathDepth ks newest nix + 2
    | _ => 0

/-! ### Values, without deep recursion over long lists -/

theorem sizeOf_member_lt {ms : Array (String × Tree)} {p : String × Tree} (h : p ∈ ms.toList) :
    sizeOf p.2 < sizeOf ms := by
  obtain ⟨l⟩ := ms
  have h1 := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := p
  simp only [Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

theorem sizeOf_element_lt {es : List Members} {e : Members} (h : e ∈ es) : sizeOf e.1 < sizeOf es := by
  have h1 := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := e
  simp only [Prod.mk.sizeOf_spec] at h1 ⊢
  omega

/-- The members of a table in key order. -/
def keyOrder (ms : List (String × Value)) : List (String × Value) := ms.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- The value of a tree: `t.abs.toValue`, by maps over arrays. -/
def Tree.toValue : Tree → Value
  | .value v => v
  | .table _ ms _ => .table (ms.toList.map fun p => (p.1, p.2.toValue)).toArray
  | .tables es =>
    .array (es.reverse.map fun e => Value.table (e.1.toList.map fun p => (p.1, p.2.toValue)).toArray).toArray
decreasing_by
  · have := sizeOf_member_lt ‹_›
    simp only [Tree.table.sizeOf_spec]
    omega
  · rename_i h1 h2
    have := sizeOf_member_lt h2
    have := sizeOf_element_lt h1
    simp only [Tree.tables.sizeOf_spec]
    omega

/-- `v.sorted`, by maps over arrays. -/
def sortedF : Value → Value
  | .array items => .array (items.toList.map sortedF).toArray
  | .table members => .table (keyOrder (members.toList.map fun p => (p.1, sortedF p.2))).toArray
  | v => v
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    simp only [Value.array.sizeOf_spec]
    cases items
    simp only [Array.mk.sizeOf_spec] at this ⊢
    omega
  · rename_i h
    have h1 := List.sizeOf_lt_of_mem h
    cases members
    obtain ⟨a, b⟩ := p
    simp only [Value.table.sizeOf_spec, Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
    omega

/-- `v.depth`, by maps over arrays. -/
def depthF : Value → Nat
  | .array items => (items.toList.map depthF).foldr max 0 + 1
  | .table members => (members.toList.map fun p => depthF p.2).foldr max 0 + 1
  | _ => 0
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    simp only [Value.array.sizeOf_spec]
    cases items
    simp only [Array.mk.sizeOf_spec] at this ⊢
    omega
  · rename_i h
    have h1 := List.sizeOf_lt_of_mem h
    cases members
    obtain ⟨a, b⟩ := p
    simp only [Value.table.sizeOf_spec, Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
    omega

end ExactJSON.TOML

end
