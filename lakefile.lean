import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "test"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "9d5945c6d3e2c5fa6e63e81f306cb3a8a99c0754"

  @[default_target]
  lean_lib «Challenge» where
    leanOptions := #[⟨`warn.sorry, false⟩]

/-- What the challenge states: the specs, the typed layer that reads and writes Lean values, and the program's
input and output. `import ExactJSON` gives them with the solution. -/
@[default_target]
lean_lib «ExactJSON»

/-- The solution: the readers, the writer and the programs that the challenge leaves open, and their proofs. -/
lean_lib «Solution» where
  globs := #[.andSubmodules `Solution]

/-- The checks: those of the library, which run, interpreted, as `ExactJSONTests` builds, and those of the program,
in `ExactJSONTests/Program.lean`, which `lake test` runs on the `exactjson` that it builds. -/
lean_lib «ExactJSONTests» where
  globs := #[.submodules `ExactJSONTests]

@[default_target]
lean_exe «exactjson» where
  root := `Main

/-- `lake test`: builds `ExactJSONTests`, whose checks run as it builds, and `exactjson`; then runs the checks of
`ExactJSONTests/Program.lean` on that `exactjson`. -/
script test do
  let pkg ← getRootPackage
  let exe ← runBuild do
    let some program ← findModule? `ExactJSONTests.Program | error "ExactJSONTests/Program.lean is missing"
    return ((← exactjson.fetch).add (← «ExactJSONTests».fetch)).add (← program.irArts.fetch)
  let programFile := pkg.dir / "ExactJSONTests" / "Program.lean"
  let child ← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                                 args := #["--run", programFile.toString, exe.toString] }
  child.wait
