"""Cross-check exactjson yaml against the YAML test suite (https://github.com/yaml/yaml-test-suite).

    lake build exactjson && python3 python/crosscheck_yaml.py SUITE

SUITE is the suite's data (its ``data`` branch, or the data of a release, unpacked), or a directory
above it. Each case is a directory ``<id>`` or ``<id>/<n>`` with an ``in.yaml``, and either an
``error`` file, when the text is not YAML, or most often an ``in.json`` of the values of its
documents.

1. No text that the suite marks as an error is read.
2. Each text that exactjson yaml reads and the suite has an ``in.json`` for holds the one value of that
   ``in.json``: numbers equal exactly, an integer to the decimal of the same number.
3. The valid texts that exactjson yaml refuses, the texts outside the subset, are counted, and so are the
   texts it reads that the suite has no ``in.json`` for.
"""

import decimal
import json
import subprocess
import sys
from pathlib import Path

EXE = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "exactjson"


def cases(root):
    """The case directories under ``root`` and their ids, ``<id>`` or ``<id>/<n>``, each once, however many
    links (the suite's ``tags/`` and ``name/``) lead to it."""
    seen = set()
    for path in sorted(root.rglob("in.yaml")):
        case = path.parent.resolve()
        if case not in seen:
            seen.add(case)
            yield (f"{case.parent.name}/{case.name}" if case.name.isdigit() else case.name), case


def documents(text):
    """The JSON values of ``text``, one after another, with decimals for numbers with a point."""
    decoder = json.JSONDecoder(parse_float=decimal.Decimal)
    values, i = [], 0
    while True:
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        if i == len(text):
            return values
        value, i = decoder.raw_decode(text, i)
        values.append(value)


def same(a, b):
    """Equal as JSON values: numbers by their exact value, booleans apart from numbers."""
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and a == b
    if isinstance(a, (int, decimal.Decimal)) and isinstance(b, (int, decimal.Decimal)):
        return a == b
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    return a == b


def read(case):
    """What exactjson yaml writes for the case's ``in.yaml``, or None when it refuses it."""
    with (case / "in.yaml").open("rb") as text:
        p = subprocess.run([str(EXE), "yaml"], stdin=text, capture_output=True)
    if p.returncode == 1:
        return None
    if p.returncode != 0 or not p.stdout.endswith(b"\n"):
        sys.exit(f"exactjson yaml fails on {case}: exit {p.returncode}, {p.stderr.decode().strip()}")
    return p.stdout.decode()


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: python3 python/crosscheck_yaml.py SUITE")
    root = Path(sys.argv[1])
    errors_read, different = [], []
    total = errors = agreed = refused = unchecked = 0
    for name, case in cases(root):
        total += 1
        out = read(case)
        if (case / "error").exists():
            errors += 1
            if out is not None:
                errors_read.append(name)
        elif out is None:
            refused += 1
        elif (case / "in.json").exists():
            expected = documents((case / "in.json").read_text(encoding="utf-8"))
            if len(expected) != 1 or not same(documents(out)[0], expected[0]):
                different.append(name)
            else:
                agreed += 1
        else:
            unchecked += 1
    if total == 0:
        sys.exit(f"no cases under {root}")
    for name in errors_read:
        print(f"read, but the suite marks it an error: {name}")
    for name in different:
        print(f"read differently from its in.json: {name}")
    print(f"crosscheck: {total} cases; {errors} errors, {len(errors_read)} of them read; {agreed} texts read as "
          f"their in.json, {len(different)} read differently; {refused} valid texts refused, outside the "
          f"subset; {unchecked} read without an in.json")
    if errors_read or different:
        sys.exit(1)


if __name__ == "__main__":
    main()
