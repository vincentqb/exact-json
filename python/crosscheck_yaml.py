import decimal
import json
import subprocess
import sys
from pathlib import Path

EXE = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "exactjson"


def cases(root):
    seen = set()
    for path in sorted(root.rglob("in.yaml")):
        case = path.parent.resolve()
        if case not in seen:
            seen.add(case)
            yield (f"{case.parent.name}/{case.name}" if case.name.isdigit() else case.name), case


def documents(text):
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
