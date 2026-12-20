import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "test"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

@[default_target]
lean_lib «ExactJSON»

lean_lib «ExactJSONSolution» where
  roots := #[`ExactJSON.Solution]
  globs := #[.andSubmodules `ExactJSON.Solution]

lean_lib «ExactJSONTests» where
  globs := #[.submodules `ExactJSONTests]

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "2bc4e0cc0ec9d786c26024e30c9ace9fce2e8e50"

  @[default_target]
  lean_lib «ExactJSONChallenge» where
    roots := #[`ExactJSON.Challenge]
    leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_exe «exactjson» where
  root := `ExactJSON.Main

script test do
  let pkg ← getRootPackage
  let exe ← runBuild do
    let some program ← findModule? `ExactJSONTests.Program | error "ExactJSONTests/Program.lean is missing"
    return ((← exactjson.fetch).add (← «ExactJSONTests».fetch)).add (← program.irArts.fetch)
  let programFile := pkg.dir / "ExactJSONTests" / "Program.lean"
  let child ← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                                 args := #["--run", programFile.toString, exe.toString] }
  child.wait
