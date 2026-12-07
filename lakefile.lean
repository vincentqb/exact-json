import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "tests"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "84a63a0a1a975c99a1e8c074af710fa37900f8cb"

  lean_lib «Challenge» where
    leanOptions := #[⟨`warn.sorry, false⟩]

  lean_exe «tests» where
    root := `ExactJSON.Tests

  @[default_target]
  target statement pkg : Unit := do
    return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())

@[default_target]
lean_lib «ExactJSON» where
  roots := #[`ExactJSON.Solution, `ExactJSON]

@[default_target]
lean_exe «exactjson» where
  root := `ExactJSON.Main
