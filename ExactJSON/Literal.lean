module

public import ExactJSON.ValueLaws
public import ExactJSON.Derive
public meta import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Elab.Tactic.Simproc

public section

namespace ExactJSON.Members

theorem all_of_lt {a b : String} (h : a < b) : (some a).all (· < b) = true := decide_eq_true h

end ExactJSON.Members

end

public meta section

namespace ExactJSON

open Lean Meta Simp

private def literalMember? (e : Expr) : Option (String × Expr) :=
  match e.app4? ``Prod.mk with
  | some (_, _, .lit (.strVal key), value) => some (key, value)
  | _ => none

private def ltProof (a b : String) : MetaM Expr := do
  return mkApp3 (mkConst ``Derive.string_lt) (toExpr a.toList) (toExpr b.toList) (← mkEqRefl (mkConst ``true))

private def membersOf (lo : Option String) : List (String × Expr) → MetaM (Option Expr)
  | [] => return mkApp (mkConst ``Members.nil) (toExpr lo)
  | (key, value) :: rest => do
    let above ← match lo with
      | none => some <$> mkEqRefl (mkConst ``true)
      | some previous =>
        if previous < key then
          some <$> (return mkApp3 (mkConst ``Members.all_of_lt) (toExpr previous) (toExpr key) (← ltProof previous key))
        else pure none
    let some above := above | return none
    let some rest ← membersOf (some key) rest | return none
    return mkApp5 (mkConst ``Members.cons) (toExpr lo) (toExpr key) above value rest

simproc_decl Value.reduceTableOf (Value.tableOf _) := fun e => do
  let some (_, items) := e.appArg!.listLit? | return .continue
  let some items := items.mapM literalMember? | return .continue
  let some members ← membersOf none items | return .continue
  let table := mkApp (mkConst ``Value.table) members
  let proof ← mkExpectedTypeHint (mkApp (mkConst ``Value.tableOf_toList) members) (← mkEq e table)
  return .done { expr := table, proof? := proof }

end ExactJSON

end
