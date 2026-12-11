import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "test"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "a8a1ec7a83d04440ebb61135358afe20b4c816d6"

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

/-- The checks: those of the library, which run, interpreted, as `Tests` builds, and those of the program, in
`Tests/Program.lean`, which `lake test` runs on the `exactjson` that it builds. -/
lean_lib «Tests» where
  globs := #[.submodules `Tests]

@[default_target]
lean_exe «exactjson» where
  root := `Main

/-- `lake test`: builds `Tests`, whose checks run as it builds, and `exactjson`; then runs the checks of
`Tests/Program.lean` on that `exactjson`. -/
script test do
  let pkg ← getRootPackage
  let exe ← runBuild do
    let some program ← findModule? `Tests.Program | error "Tests/Program.lean is missing"
    return ((← exactjson.fetch).add (← «Tests».fetch)).add (← program.irArts.fetch)
  let child ← IO.Process.spawn { cmd := (← getLean).toString, cwd := pkg.dir, env := ← getAugmentedEnv
                                 args := #["--run", (pkg.dir / "Tests" / "Program.lean").toString, exe.toString] }
  child.wait
