module

public import ExactJSONCLI.Spec
meta import SoftwareChallenge

public section

namespace ExactJSON.CLI

def normalizer : FramedReader.{0} (FrameError ReadError) String := sorry

theorem normalizer_run (b : ByteArray) : normalizer.run b = output b := by
  sorry

theorem normalizer_run_rejects_silent :
    kill normalizer_run (normalizer :=
      { State := Unit, start := (), step := fun s _ => (s, none), finish := fun _ => none }) := by
  sorry

theorem normalizer_run_rejects_lines :
    kill normalizer_run (normalizer :=
      { State := (Value.reader maxDepth).lines.State, start := (Value.reader maxDepth).lines.start,
        step := fun s x =>
          let r := (Value.reader maxDepth).lines.step s x
          (r.1, r.2.map (·.map fun v => v.render ++ "\n")),
        finish := fun s => ((Value.reader maxDepth).lines.finish s).map (·.map fun v => v.render ++ "\n") }) := by
  sorry

end ExactJSON.CLI
