# ExactJSON

Canonical, strictly typed JSON for Lean, with readers of YAML and TOML, a JSON-RPC 2.0 server and JSON Patch,
organized as one [Lean Software Challenge](https://github.com/vincentqb/lean-software-challenge): what the library
and its program promise is stated in Lean, as the headlines of [`Challenge.lean`](Challenge.lean), against the specs
of the owner's modules in [`ExactJSON/`](ExactJSON), and proved by the solution in [`Solution/`](Solution).
[`Main.lean`](Main.lean) is the one program, `exactjson`, which runs every part.

```sh
lake build                       # the library and the program
lake test                        # the checks of the library, as they build, and of the program
lake -R -Kchallenge=on build     # once: also the statement and its kills
lake lint                        # which headlines are proved, and what is assumed
lake comparator --config .lake/build/softwareChallenge/solver.json  # the kernel replays the proofs
```

The library requires nothing. Only the challenge needs Lean Software Challenge, at a pinned commit, and Lake adds
it only when the package is configured with `-Kchallenge=on`; the setting holds until the next `-R`. Use the library
from another package with

```toml
[[require]]
name = "exactjson"
git = "<this repository>"
```

and `import ExactJSON`.

## JSON

The library reads through one streaming reader, and spells each reading one way:

- `(Value.reader maxDepth).run b` reads one JSON text, of a value nested at most `maxDepth` deep;
- `(Value.reader maxDepth).lines.run b` reads JSON Lines, and `(Value.reader maxDepth).seq.run b` a JSON text
  sequence (RFC 7464), with one result per line or element, so that a part that fails does not end the rest;
- `(Value.reader maxDepth).decode.run b` reads an `α` that has a `FromValue` instance, derived ones included, and
  `(Value.reader maxDepth).decode.lines.run b` reads one on each line;
- `v.render` writes the canonical text of a value, and `(toValue a).render` that of an `a`.

Each of these readers also takes its bytes as they arrive, a chunk at a time: `feed` from `start`, then `finish`.
`feed_eq` proves that how the bytes are cut into chunks makes no difference.

The headlines say what each does against a spec: `render_eq`, that `render` writes the text that `write` spells out;
`reader_run`, that the reader reads what `readSpec` says: the value that the bytes hold by RFC 8259's grammar, or
the first byte that no JSON text of a value within the bound goes on with, and why; `read_begins`, that it refuses
that byte as it arrives; and `lines_stream`, `seq_stream`, `lines_reset` and `seq_reset`, how the framed readers cut
their parts. Why is the first of these rules that the byte breaks (`refusal`), as `at byte B: why`:

- UTF-8: `not UTF-8: no character begins with this byte`, or `not UTF-8: this byte does not go on with the character
  before it`;
- RFC 8259's grammar: `no JSON text goes on with this byte`;
- the bound: `values nested deeper than N are refused`;
- names: `the table already has this name`, since a table holds each name once, while RFC 8259 only asks that names
  be unique;
- surrogates: `the string holds an unpaired surrogate`, since a string holds characters, while RFC 8259's grammar
  allows a lone surrogate.

At the end of the bytes, it is `the text ends early`, or `not UTF-8: the text ends inside a character`.

## The program

```sh
exactjson [yaml | toml | rpc | patch] < in > out
```

With no argument, `exactjson` writes the canonical text of the JSON it reads. Its framing rule
([`ExactJSON/CLI/Spec.lean`](ExactJSON/CLI/Spec.lean)) reads the input as

- a JSON text sequence, when its first byte is a record separator (0x1E): each element is written as a record
  separator, its canonical text and a line feed;
- JSON Lines, when the bytes before the first line feed read as a value: each line is written as its canonical
  text and a line feed (so are no bytes: nothing is written);
- one JSON text otherwise, which may span lines, as a pretty-printed text does, and is written as its canonical text
  and a line feed.

`normalizer_run` proves that what it writes for the input is what the framing rule says. The modes:

- `exactjson yaml` and `exactjson toml` write the canonical text of the value that a YAML or TOML text holds, and a
  line feed;
- `exactjson rpc` answers each line of JSON-RPC 2.0 with a line, if the line asks for one, by the methods of the
  specification's examples; it returns 1 when the input ends inside a line, which goes unanswered;
- `exactjson patch` reads JSON Lines: for a line `{"doc": …, "patch": …}` it writes the document that the patch makes,
  and for a line `{"from": …, "to": …}` the diff that makes one value the other.

Values nested deeper than 1000 are refused. The program reads its input 64 KiB at a time, and writes each part once
it has read the chunk where the part ends; `exactjson yaml` and `exactjson toml` read the whole text first; and
`exactjson rpc` reads a byte at a time, so that it answers each line as soon as its line feed arrives, as a client
that waits for each answer needs.

With no argument and in `exactjson patch`, a part that has no output is reported on standard error by its number, as
`exactjson: part N: why` (or `exactjson patch: part N: why`), and the program exits 1; `exactjson yaml` and
`exactjson toml` report why they refuse a text, as `exactjson yaml: at byte B: why` (bytes that are not UTF-8 with the
reasons above), and exit 1; otherwise the program exits 0. With arguments that name no mode, it writes its usage and
exits 2.
[`ExactJSON/CLI/Program.lean`](ExactJSON/CLI/Program.lean) is what it runs. `lake exe exactjson < in > out` runs it;
`python3 python/crosscheck.py` compares it with CPython's `json` module, and `python3 python/bench.py` times it on
texts that load one part of the reader each.

## YAML

`YAML.read maxDepth b` reads a text exactly when, by the relations of
[`ExactJSON/YAML/Grammar.lean`](ExactJSON/YAML/Grammar.lean), it holds a value within the bound on depth
(`YAML.read_text`), and reads every JSON text as ExactJSON's reader does (`YAML.read_json`). The relations are a
subset of YAML 1.2.2: one document of block mappings and sequences, flow collections, literal block scalars and
scalars on one line, which the core schema resolves; anchors, aliases, tags, `?` keys, keys that are not strings or
that repeat, and scalars over more than one line are refused. A type with a `FromValue` instance, derived ones
included, reads from the value of a YAML text as from that of a JSON text, by `fromValue?`.
`python3 -I python/crosscheck_yaml.py SUITE` compares `exactjson yaml` with the YAML test suite.

## TOML

`TOML.read maxDepth b` reads a TOML 1.1.0 text exactly when, by the relations of
[`ExactJSON/TOML/Grammar.lean`](ExactJSON/TOML/Grammar.lean), it holds a value within the bound on depth
(`TOML.read_text`). A TOML text holds a table, its members in key order: an integer is an integer of any size; a float
is the exact decimal it writes; a date-time, a date or a time is the string that `DateTime.text` writes for it; and a
newline in a multi-line string is a line feed. Refused: the floats `inf` and `nan`, which no value holds; a byte order
mark; and a dotted key that extends a table that a header made for a table under it (`b.d = 1` under `[a]` after
`[a.b.c]`). The values that TOML texts hold within the bound are exactly the tables with no null in them
(`TOML.read_values`), so TOML holds fewer values than JSON. A type with a `FromValue` instance reads from the table
of a TOML text as from the value of a JSON text, by `fromValue?`. `python3 -I python/crosscheck_toml.py SUITE`
compares `exactjson toml` with toml-test.

## JSON-RPC 2.0

`RPC.serveLines handle maxDepth` is a JSON-RPC 2.0 server over JSON Lines, which answers each request as its bytes
arrive; `RPC.serveLines_run` proves that it answers each line with the text of the response that
[`ExactJSON/RPC/Spec.lean`](ExactJSON/RPC/Spec.lean) gives to what the line reads as. The methods are any type with a
`FromValue` instance; `derive_json` reads each constructor as a record of its named arguments, so the call
`{"jsonrpc":"2.0","method":"subtract","params":{"minuend":42,"subtrahend":23},"id":1}` reads as `subtract 42 23`.
[`ExactJSON/RPC/Demo.lean`](ExactJSON/RPC/Demo.lean) holds the methods that `exactjson rpc` serves.

## JSON Patch

[`ExactJSON/Patch/Spec.lean`](ExactJSON/Patch/Spec.lean) states JSON Pointer (RFC 6901, `Value.at?`), JSON Patch
(RFC 6902, `Value.patch`) and JSON Merge Patch (RFC 7396, `Value.mergePatch`) on ExactJSON values. A pointer's text
parses as the pointer it is the text of (`pointer_parse`), and an operation reads from the members that its `op`
takes, ignoring the others, by a lawful `FromValue` instance (`lawful_operation`, `view_operation`), so a patch is read
with `fromValue?` from what `(Value.reader maxDepth).run` reads. `Value.diff` is the patch that makes one value
another (`diff_patch`), by their structure, and is the canonical diff that the spec spells out (`diff_eq`,
`Value.diffSpec`): for two tables, in key order, the diff below each key of the first, or its `remove` when the second
lacks it, then an `add` of each member of the second whose key the first lacks; for two arrays, the diff below each
index up to the shorter length, then `remove`s from the end down or `add`s at it; else a `replace` of the whole value,
or nothing for two equal values. It is empty for a value and itself (`diff_self`), and local: values that differ in
one place have the diff of that place, below it (`diff_local`). `test` compares by `Value` equality, so `1` and `1.0`
differ. `python3 -I python/crosscheck_patch.py SUITE...` runs the cases of json-patch-tests through
`exactjson patch`.

## The checks

`lake test` builds [`ExactJSONTests/`](ExactJSONTests), whose checks of the library run, interpreted, as each
module builds, and the program; then it runs the checks of [`ExactJSONTests/Program.lean`](ExactJSONTests/Program.lean)
on that program, compiled: the exit status and the messages of each mode, inputs of megabytes, of 10⁵ entries and
at the depth limit, 10⁴ random diffs and patches, and a client of `exactjson rpc` that waits for each answer.
