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
under `[a]` after `[a.b.c]`). The values that TOML texts hold within the bound are exactly the tables with no null
in them (`read_values`), so TOML holds fewer values than JSON. A type with a `FromValue` instance decodes from
TOML as `decode` decodes it from JSON: `decodeRead (TOML.read maxDepth b)`. Run the commands above in `toml/`;
`lake exe exacttoml < input.toml` writes the JSON text of the table, and `python3 python/crosscheck.py SUITE`
compares it with toml-test.

## JSON Patch

[`patch/`](patch) is a fifth package, `exactjson_patch`, with its own challenge,
[`patch/Patch/Challenge.lean`](patch/Patch/Challenge.lean), and no program. Its spec states JSON Pointer (RFC 6901,
`Value.at?`), JSON Patch (RFC 6902, `Value.patch`) and JSON Merge Patch (RFC 7396, `Value.mergePatch`) on ExactJSON
values. A pointer's text parses as the pointer it is the text of (`Pointer.parse?`), and an operation reads from the
members that its `op` takes, ignoring the others, by a lawful `FromValue` instance, so a patch is read with
`fromValue?` from what `(Value.reader maxDepth).run` reads. `Value.diff` is the patch that makes one value another, by
their structure, and is the canonical diff that the spec spells out (`Value.diffSpec`): for two tables, in key order,
the diff below each key of the first, or its `remove` when the second lacks it, then an `add` of each member of the
second whose key the first lacks; for two arrays, the diff below each index up to the shorter length, then `remove`s
from the end down or `add`s at it; else a `replace` of the whole value, or nothing for two equal values. It is empty
for a value and itself, and local: values that differ in one place have the diff of that place, below it. `test`
compares by `Value` equality, so `1` and `1.0` differ. Run the commands above in `patch/`;
`python3 -I python/crosscheck.py SUITE...` runs the cases of json-patch-tests.
