# ExactJSON

Canonical JSON for Lean, with YAML, TOML, JSON-RPC 2.0 and JSON Patch, as a
[Lean Software Challenge](https://github.com/vincentqb/lean-software-challenge).

    lake build && lake test
    lake -R -Kchallenge=on build && lake lint && lake comparator --config .lake/build/softwareChallenge/solver.json
    lake exe exactjson [yaml | toml | rpc | patch] < in > out
    python3 -I python/crosscheck.py
    python3 -I python/bench.py
    python3 -I python/crosscheck_yaml.py YAML_TEST_SUITE_DATA
    python3 -I python/crosscheck_toml.py TOML_TEST/tests
    python3 -I python/crosscheck_patch.py JSON_PATCH_TESTS/tests.json JSON_PATCH_TESTS/spec_tests.json
