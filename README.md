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

## JSON-RPC 2.0

[`rpc/`](rpc) is a second package, `exactjson_rpc`, with its own challenge,
[`rpc/RPC/Challenge.lean`](rpc/RPC/Challenge.lean): a JSON-RPC 2.0 server over ExactJSON's reader, for one
message (`serve`) and for JSON Lines as their bytes arrive (`serveLines`). The methods are any type with a
`FromValue` instance; `derive_json` reads each constructor as a record of its named arguments, so the call
`{"jsonrpc":"2.0","method":"subtract","params":{"minuend":42,"subtrahend":23},"id":1}` reads as
`subtract 42 23`. Run the commands above in `rpc/`; `lake exe exactjson-rpc` serves the methods of the
specification's examples.
