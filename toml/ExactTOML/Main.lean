module

public import ExactTOML
public import ExactJSON.Cli
import ExactTOML.Solution

open ExactJSON

public def main (args : List String) : IO UInt32 := readerMain "TOML" "table" TOML.read args
