# ExactJSON

Canonical, strictly typed JSON for Lean, organized as a
[Lean Software Challenge](https://github.com/vincentqb/lean-software-challenge): what the library
promises is stated in Lean, as the headlines of [`Challenge.lean`](Challenge.lean), described in
[`formalization.toml`](formalization.toml), and proved in `ExactJSON/`.

```sh
lake build                       # the library and the CLI
lake -R -Kchallenge=on build     # once: also the statement, its checks and the tests
lake lint                        # which headlines are proved, and what is assumed
lake test                        # the tests
lake comparator                  # the kernel replays the proofs against Challenge.lean
```

The library requires nothing. Only the challenge needs Lean Software Challenge, at a pinned commit,
and Lake adds it only when the package is configured with `-Kchallenge=on`; the setting holds until
the next `-R`. Use the library from another package with

```toml
[[require]]
name = "exactjson"
git = "<this repository>"
```

JSON Lines and JSON text sequences (RFC 7464) read as their bytes arrive, with one result per line or element, so
a part that fails does not end the rest. `lake exe exactjson check < input.jsonl` reports each line that is not
canonical, by its number, and `lake exe exactjson canon --lines` writes the canonical text of each line;
`check --seq` and `canon --seq` do the same for the elements of a JSON text sequence. `lake exe exactjson` lists the
other modes.

## JSON-RPC 2.0

[`rpc/`](rpc) is a second package, `exactjson_rpc`, with its own challenge,
[`rpc/RPC/Challenge.lean`](rpc/RPC/Challenge.lean): a JSON-RPC 2.0 server over ExactJSON's reader, for one
message (`serve`) and for JSON Lines as their bytes arrive (`serveLines`). The methods are any type with a
`FromValue` instance; `derive_json` reads each constructor as a record of its named arguments, so the call
`{"jsonrpc":"2.0","method":"subtract","params":{"minuend":42,"subtrahend":23},"id":1}` reads as
`subtract 42 23`. Run the commands above in `rpc/`; `lake exe exactjson-rpc` serves the methods of the
specification's examples.

## YAML

[`yaml/`](yaml) is a third package, `exactjson_yaml`, with its own challenge,
[`yaml/YAML/Challenge.lean`](yaml/YAML/Challenge.lean): a reader of YAML into ExactJSON values (`read`) that reads a
text exactly when, by the relations of [`yaml/ExactYAML/Grammar.lean`](yaml/ExactYAML/Grammar.lean), it holds a
value within the bound on depth, and reads every JSON text as ExactJSON does. The relations are a subset of
YAML 1.2.2: one document of block mappings and sequences, flow collections, literal block scalars and scalars on one
line, which the core schema resolves; anchors, aliases, tags, `?` keys, keys that are not strings or that repeat,
and scalars over more than one line are refused. A type with a `FromValue` instance, derived ones included, decodes
from YAML as `decode` decodes it from JSON: `decodeRead (YAML.read maxDepth b)`. Run the commands above in `yaml/`;
`lake exe exactyaml < input.yaml` writes the JSON text of the value, and `python3 python/crosscheck.py SUITE`
compares it with the YAML test suite.

## TOML

[`toml/`](toml) is a fourth package, `exactjson_toml`, with its own challenge,
[`toml/TOML/Challenge.lean`](toml/TOML/Challenge.lean): a reader of TOML 1.1.0 into ExactJSON values (`read`) that
reads a text exactly when, by the relations of [`toml/ExactTOML/Grammar.lean`](toml/ExactTOML/Grammar.lean), it holds
a value within the bound on depth. A TOML text holds a table, its members in key order: an integer is an integer of
any size; a float is the exact decimal it writes; a date-time, a date or a time is the string that `DateTime.text`
writes for it; and a newline in a multi-line string is a line feed. Refused: the floats `inf` and `nan`, which no value
holds; a byte order mark; and a dotted key that extends a table that a header made for a table under it (`b.d = 1`
under `[a]` after `[a.b.c]`). The values that TOML texts hold within the bound are exactly the valid tables with no
null in them (`read_values`), so TOML holds fewer values than JSON. A type with a `FromValue` instance decodes from
TOML as `decode` decodes it from JSON: `decodeRead (TOML.read maxDepth b)`. Run the commands above in `toml/`;
`lake exe exacttoml < input.toml` writes the JSON text of the table, and `python3 python/crosscheck.py SUITE`
compares it with toml-test.
