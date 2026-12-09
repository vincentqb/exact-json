module

public import ExactYAML
public import ExactJSON.Cli
import ExactYAML.Solution

open ExactJSON

public def main (args : List String) : IO UInt32 := readerMain "YAML" "value" YAML.read args
