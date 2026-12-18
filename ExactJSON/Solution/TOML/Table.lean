module

public import ExactJSON.TOML.Grammar
public import ExactJSON.ValueLaws

@[expose] public section

namespace ExactJSON.TOML

abbrev Index := Std.ExtTreeMap String Nat compare

inductive Tree where
  | value (v : Value)
  | table (kind : Kind) (members : Array (String × Tree)) (index : Index)
  | tables (elements : List (Array (String × Tree) × Index))

inductive Clash where
  | value
  | inlineTable
  | array
  | implicit
  | header
  | dotted
  | tables
  deriving DecidableEq

structure Why where
  rest : Nat
  clash : Clash
  defines : Bool := false
  deriving DecidableEq

def Tree.clash : Tree → Clash
  | .value (.table _) => .inlineTable
  | .value (.array _) => .array
  | .value _ => .value
  | .table .implicit _ _ => .implicit
  | .table .header _ _ => .header
  | .table (.dotted _) _ _ => .dotted
  | .tables _ => .tables

abbrev Entries : Type := Array (String × Tree) × Index

mutual

def Tree.abs : Tree → Node
  | .value v => .value v
  | .table kind ⟨ms⟩ _ => .table kind (absMembers ms)
  | .tables es => .tables (absElements es)

def absMembers : List (String × Tree) → List (String × Node)
  | [] => []
  | (k, t) :: rest => (k, t.abs) :: absMembers rest

def absElements : List Entries → List (List (String × Node))
  | [] => []
  | (⟨ms⟩, _) :: rest => absMembers ms :: absElements rest

end

abbrev modifyAt (ms : Array (String × Tree)) (i : Nat) (f : String × Tree → Except Why (String × Tree)) :
    Except Why (Array (String × Tree)) :=
  ms.modifyM i f

def tput (n : Nat) (ms : Array (String × Tree)) (ix : Index) : List String → Value → Except Why Entries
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

def twithin (f : Array (String × Tree) → Index → Except Why Entries) :
    List String → Array (String × Tree) → Index → Except Why Entries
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

def tunderHeader (f : String → Array (String × Tree) → Index → Except Why Entries) :
    List String → Array (String × Tree) → Index → Except Why Entries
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

def tdefine (k : String) (ms : Array (String × Tree)) (ix : Index) : Except Why Entries :=
  match ix[k]? with
  | none => let i := ms.size; .ok (ms.push (k, .table .header #[] ∅), ix.insert k i)
  | some i =>
    match modifyAt ms i (fun (key, t) =>
        match t with
        | .table .implicit inner iix => .ok (key, .table .header inner iix)
        | t => .error ⟨1, t.clash, true⟩) with
    | .ok ms' => .ok (ms', ix)
    | .error e => .error e

def tappend (k : String) (ms : Array (String × Tree)) (ix : Index) : Except Why Entries :=
  match ix[k]? with
  | none => let i := ms.size; .ok (ms.push (k, .tables [(#[], ∅)]), ix.insert k i)
  | some i =>
    match modifyAt ms i (fun (key, t) =>
        match t with
        | .tables es => .ok (key, .tables ((#[], ∅) :: es))
        | t => .error ⟨1, t.clash, true⟩) with
    | .ok ms' => .ok (ms', ix)
    | .error e => .error e

def pathDepth : List String → List (String × Node) → Nat
  | [], _ => 0
  | k :: ks, ms =>
    match ms.lookup k with
    | some (.table _ inner) => pathDepth ks inner + 1
    | some (.tables (newest :: _)) => pathDepth ks newest + 2
    | _ => 0

def tpathDepth : List String → Array (String × Tree) → Index → Nat
  | [], _, _ => 0
  | k :: ks, ms, ix =>
    match ix[k]?.bind (ms[·]?) with
    | some (_, .table _ inner iix) => tpathDepth ks inner iix + 1
    | some (_, .tables ((newest, nix) :: _)) => tpathDepth ks newest nix + 2
    | _ => 0

theorem sizeOf_member_lt {ms : Array (String × Tree)} {p : String × Tree} (h : p ∈ ms.toList) :
    sizeOf p.2 < sizeOf ms := by
  obtain ⟨l⟩ := ms
  have h1 := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := p
  simp only [Array.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

theorem sizeOf_element_lt {es : List Entries} {e : Entries} (h : e ∈ es) : sizeOf e.1 < sizeOf es := by
  have h1 := List.sizeOf_lt_of_mem h
  obtain ⟨a, b⟩ := e
  simp only [Prod.mk.sizeOf_spec] at h1 ⊢
  omega

def Tree.toValue : Tree → Value
  | .value v => v
  | .table _ ms _ => .tableOf (ms.toList.map fun p => (p.1, p.2.toValue))
  | .tables es =>
    .array (es.reverse.map fun e => Value.tableOf (e.1.toList.map fun p => (p.1, p.2.toValue))).toArray
decreasing_by
  · have := sizeOf_member_lt ‹_›
    simp only [Tree.table.sizeOf_spec]
    omega
  · rename_i h1 h2
    have := sizeOf_member_lt h2
    have := sizeOf_element_lt h1
    simp only [Tree.tables.sizeOf_spec]
    omega

def depthF : Value → Nat
  | .array items => (items.toList.map depthF).foldr max 0 + 1
  | .table members => (members.toList.attach.map fun p => depthF p.1.2).foldr max 0 + 1
  | _ => 0
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    simp only [Value.array.sizeOf_spec]
    cases items
    simp only [Array.mk.sizeOf_spec] at this ⊢
    omega
  · have := Members.sizeOf_lt_of_mem_toList members p.2
    simp only [Value.table.sizeOf_spec]
    omega

end ExactJSON.TOML

end
