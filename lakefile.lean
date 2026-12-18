import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "test"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "df6f8eff88956b006531a0e759aa99a01f599be7"

  @[default_target]
  lean_lib «Challenge» where
    leanOptions := #[⟨`warn.sorry, false⟩]

@[default_target]
lean_lib «ExactJSON»

lean_lib «Solution» where
  globs := #[.andSubmodules `Solution]

lean_lib «ExactJSONTests» where
  globs := #[.submodules `ExactJSONTests]

@[default_target]
lean_exe «exactjson» where
  root := `Main

script test do
  let pkg ← getRootPackage
  let exe ← runBuild do
    let some program ← findModule? `ExactJSONTests.Program | error "ExactJSONTests/Program.lean is missing"
    return ((← exactjson.fetch).add (← «ExactJSONTests».fetch)).add (← program.irArts.fetch)
  let programFile := pkg.dir / "ExactJSONTests" / "Program.lean"
  let child ← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                                 args := #["--run", programFile.toString, exe.toString] }
  child.wait
