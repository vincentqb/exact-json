import Lake
open Lean Lake DSL

package «exactjson» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  testDriver := "tests"
  lintDriver := if (get_config? challenge).isSome then "software_challenge/lint" else ""

meta if (get_config? challenge).isSome then do
  require software_challenge from git "https://github.com/vincentqb/lean-software-challenge" @
    "e800cf3191eba0b608f647152032866d163c2ad0"

  lean_lib «Challenge» where
    leanOptions := #[⟨`warn.sorry, false⟩]

  lean_exe «tests» where
    root := `ExactJSON.Tests

  target nativeO pkg : System.FilePath := do
    let src ← inputTextFile (pkg.dir / "c" / "native.c")
    buildLeanO (pkg.buildDir / "c" / "native.o") src #["-fPIC"]

  extern_lib «native» pkg := do
    buildStaticLib (pkg.staticLibDir / nameToStaticLib "native") #[← nativeO.fetch]

  @[default_target]
  target statement pkg : Unit := do
    return (← pkg.fetchFacetJob `softwareChallengeStatement).map (fun _ => ())

@[default_target]
lean_lib «ExactJSON» where
  roots := #[`ExactJSON.Solution, `ExactJSON]

@[default_target]
lean_exe «exactjson» where
  root := `ExactJSON.Main
