import Lake
open Lean Lake DSL

package «exactjson_toml» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "tests"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

require exactjson from ".."

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "84a63a0a1a975c99a1e8c074af710fa37900f8cb"

  lean_lib «Challenge» where
    roots := #[`TOML.Challenge]
    leanOptions := #[⟨`warn.sorry, false⟩]

  lean_exe «tests» where
    root := `ExactTOML.Tests

  @[default_target]
  target statement pkg : Unit := do
    return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())

@[default_target]
lean_lib «ExactTOML» where
  roots := #[`ExactTOML.Solution, `ExactTOML]

@[default_target]
lean_exe «exacttoml» where
  root := `ExactTOML.Main
