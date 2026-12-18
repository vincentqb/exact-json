module

import ExactJSON.CLI.Program
import ExactJSON.RPC.Demo
import ExactJSON.Solution

open ExactJSON in
public def main (args : List String) : IO UInt32 := do
  CLI.program
    { normalizer := CLI.normalizer
      yaml := YAML.read CLI.maxDepth
      toml := TOML.read CLI.maxDepth
      server := RPC.serveLines RPC.Demo.handle CLI.maxDepth
      lines := (Value.reader CLI.maxDepth).lines
      render := Value.render
      patch := fromValue?
      diff := Value.diff }
    args ⟨← IO.getStdin, ← IO.getStdout, ← IO.getStderr⟩
