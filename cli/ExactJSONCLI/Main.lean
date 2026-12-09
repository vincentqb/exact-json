module

import ExactJSONCLI.Program

open ExactJSON.CLI

public def main (args : List String) : IO UInt32 := do
  program args (← IO.getStdin) (← IO.getStdout) (← IO.getStderr)
