module

public meta import Lean.Elab.SyntheticMVars

public meta section

namespace ExactJSON.Kill

open Lean Elab Term Meta

/-- `kill% h (f := e) …` states what the challenge's `kill h (f := e) …` states: that headline `h` fails once each
hole `f` is replaced by the closed term `e`. It elaborates each `e` against the type of `f` and replaces every
occurrence of `f` in the statement of `h`, as Lean Software Challenge does, so that the solution states each kill
exactly as the challenge does without depending on Lean Software Challenge. -/
syntax (name := killStatement) "kill% " ident (ppSpace Lean.Parser.Term.namedArgument)+ : term

@[term_elab killStatement] def elabKill : TermElab := fun stx _ => do
  let headline ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let mut statement := (← getConstInfo headline).type
  for argument in stx[2].getArgs do
    let hole ← realizeGlobalConstNoOverloadWithInfo argument[1]
    let wrong ← elabTermEnsuringType argument[3] (← getConstInfo hole).type
    synthesizeSyntheticMVarsNoPostponing
    statement := statement.replace fun expr => if expr.isConstOf hole then some wrong else none
  instantiateMVars (mkNot statement)

/-- The statement of the challenge's `witness h`: the hypotheses of headline `h`, up to its last one, can hold
together. -/
def witnessOf (headline : Expr) : MetaM (Option Expr) :=
  forallTelescopeReducing headline fun binders conclusion => do
    let hypotheses := if conclusion.isFalse then binders.pop else binders
    let some last ← hypotheses.reverse.findM? fun binder => do isProp (← inferType binder) | return none
    withNewBinderInfos (binders.map (·.fvarId!, .default)) do
      some <$> (binders.takeWhile (· != last)).foldrM (init := ← inferType last) fun binder body => do
        mkAppM ``Exists #[← mkLambdaFVars #[binder] body]

/-- `witness% h` states what the challenge's `witness h` states. -/
syntax (name := witnessStatement) "witness% " ident : term

@[term_elab witnessStatement] def elabWitness : TermElab := fun stx _ => do
  let headline ← realizeGlobalConstNoOverloadWithInfo stx[1]
  return (← witnessOf (← getConstInfo headline).type).getD (mkConst ``True)

end ExactJSON.Kill
