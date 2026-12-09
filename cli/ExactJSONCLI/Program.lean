module

public import ExactJSONCLI.Solution

public section

namespace ExactJSON.CLI

/-- What `exactjson` writes when it is given an argument. -/
def usage : String :=
  "usage: exactjson < input > output\n" ++
  "  write the canonical text of each value that standard input holds, and a line feed after each:\n" ++
  "  of each element of a JSON text sequence, after its record separator, when the input starts with one;\n" ++
  "  of each line of JSON Lines, when the bytes before the first line feed read as a value;\n" ++
  "  and otherwise of the one JSON text, which may span lines\n" ++
  "  report each part that has no value, by its number, and exit 1 if there is one\n" ++
  "  values nested deeper than 1000 are refused\n"

/-- Writes what `normalizer` yields for parts numbered on from `count`: each text to `stdout`, and why each part
that has none has none to `stderr`. The new count, and whether every part so far has a value. -/
def emit (stdout stderr : IO.FS.Stream) (parts : Array (Except (FrameError ReadError) String)) :
    Nat × Bool → IO (Nat × Bool)
  | (count, ok) => do
    let mut count := count
    let mut ok := ok
    for part in parts do
      count := count + 1
      match part with
      | .ok text => stdout.putStr text
      | .error e =>
        stderr.putStrLn s!"exactjson: part {count}: {e.text ReadError.text}"
        ok := false
    return (count, ok)

/-- `exactjson` on the given streams. With no arguments, it reads `stdin` by `normalizer` as its bytes arrive, 64 KiB
at a time; writes the text of each part that has a value to `stdout`, in turn, and why each part that has none has
none to `stderr`; and returns 1 if a part has no value, and 0 otherwise. With any argument, it writes the usage to
`stderr` and returns 2. -/
def program (args : List String) (stdin stdout stderr : IO.FS.Stream) : IO UInt32 := do
  unless args.isEmpty do
    stderr.putStr usage
    return 2
  let mut state := normalizer.start
  let mut tally := (0, true)
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    let (next, parts) := normalizer.feed state chunk
    state := next
    tally ← emit stdout stderr parts tally
    stdout.flush
  tally ← emit stdout stderr (normalizer.finish state).toArray tally
  stdout.flush
  return if tally.2 then 0 else 1

end ExactJSON.CLI

end
