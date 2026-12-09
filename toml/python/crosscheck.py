"""Cross-check exacttoml against toml-test (https://github.com/toml-lang/toml-test).

    lake build exacttoml && python3 python/crosscheck.py SUITE

SUITE is toml-test's ``tests`` directory: its file list ``files-toml-1.1.0`` names the cases of TOML
1.1.0, each ``valid/<name>.toml`` with the ``valid/<name>.json`` of its values, tagged with their
TOML types, or ``invalid/<name>.toml``.

1. No invalid text is read.
2. Each valid text is read as the table of its ``.json``, mapped to the values that ExactJSON holds:
   strings, integers and booleans as themselves; a float as the exact decimal of its text, a zero
   keeping its sign; a date-time as the string that ExactJSON's ``DateTime.text`` writes for it; and
   arrays and tables item by item.
3. A valid text with a float that is inf or nan is refused, as no value holds it; it is counted
   apart.
"""

import decimal
import json
import re
import subprocess
import sys
from pathlib import Path

EXE = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "exacttoml"

DATE = r"(\d{4})-(\d{2})-(\d{2})"
TIME = r"(\d{2}):(\d{2})(?::(\d{2})(?:\.(\d+))?)?"
OFFSET = r"([Zz]|[+-]\d{2}:\d{2})"


class NoValue(Exception):
    """A float that is inf or nan, which no value holds."""


def time_text(hour, minute, second, fraction):
    """The text of a time as ``LocalTime.text`` writes it: seconds 0 when left out, the fraction cut at
    nine digits and without its trailing zeros."""
    text = f"{hour}:{minute}:{second or '00'}"
    digits = (fraction or "")[:9].rstrip("0")
    return text + ("." + digits if digits else "")


def offset_text(offset):
    """The text of an offset as ExactJSON writes it: ``Z`` for none, else a sign, hours and minutes."""
    if offset in ("Z", "z"):
        return "Z"
    minutes = int(offset[1:3]) * 60 + int(offset[4:6])
    if minutes == 0:
        return "Z"
    return offset[0] + offset[1:]


def datetime_text(kind, value):
    """The string that ``DateTime.text`` writes for the date-time of the tagged value."""
    if kind == "date-local":
        m = re.fullmatch(DATE, value)
        return f"{m[1]}-{m[2]}-{m[3]}"
    if kind == "time-local":
        m = re.fullmatch(TIME, value)
        return time_text(*m.groups())
    m = re.fullmatch(DATE + r"[Tt ]" + TIME + (OFFSET if kind == "datetime" else ""), value)
    if m is None:
        sys.exit(f"unexpected {kind} {value!r}")
    text = f"{m[1]}-{m[2]}-{m[3]}T" + time_text(m[4], m[5], m[6], m[7])
    return text + (offset_text(m[8]) if kind == "datetime" else "")


def expected(tagged):
    """The value that the tagged value of toml-test maps to, with decimals for floats."""
    if isinstance(tagged, list):
        return [expected(x) for x in tagged]
    if (isinstance(tagged, dict) and len(tagged) == 2 and isinstance(tagged.get("type"), str)
            and isinstance(tagged.get("value"), str)):
        kind, value = tagged["type"], tagged["value"]
        if kind == "string":
            return value
        if kind == "integer":
            return int(value)
        if kind == "bool":
            return {"true": True, "false": False}[value]
        if kind == "float":
            if value.lstrip("+-") in ("inf", "nan"):
                raise NoValue
            return decimal.Decimal(value)
        if kind in ("datetime", "datetime-local", "date-local", "time-local"):
            return datetime_text(kind, value)
        sys.exit(f"unexpected type {kind!r}")
    if isinstance(tagged, dict):
        return {k: expected(v) for k, v in tagged.items()}
    sys.exit(f"unexpected value {tagged!r}")


def same(a, b):
    """Equal as values: decimals by their exact value and the sign of a zero, apart from integers."""
    if type(a) is not type(b):
        return False
    if isinstance(a, decimal.Decimal):
        return a == b and a.is_signed() == b.is_signed()
    if isinstance(a, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    return a == b


def read(path):
    """The value that exacttoml reads from the text at ``path``, or None when it refuses it."""
    with path.open("rb") as text:
        p = subprocess.run([str(EXE)], stdin=text, capture_output=True)
    if p.returncode == 1:
        return None
    if p.returncode != 0 or not p.stdout.endswith(b"\n"):
        sys.exit(f"exacttoml fails on {path}: exit {p.returncode}, {p.stderr.decode().strip()}")
    return json.loads(p.stdout.decode(), parse_float=decimal.Decimal)


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: python3 python/crosscheck.py SUITE")
    root = Path(sys.argv[1])
    names = [n for n in (root / "files-toml-1.1.0").read_text().split() if n.endswith(".toml")]
    invalid_read, valid_refused, different = [], [], []
    valid = invalid = agreed = no_value = 0
    for name in names:
        path = root / name
        out = read(path)
        if name.startswith("invalid/"):
            invalid += 1
            if out is not None:
                invalid_read.append(name)
            continue
        valid += 1
        try:
            want = expected(json.loads(path.with_suffix(".json").read_text(encoding="utf-8")))
        except NoValue:
            if out is None:
                no_value += 1
            else:
                different.append(name)
            continue
        if out is None:
            valid_refused.append(name)
        elif same(out, want):
            agreed += 1
        else:
            different.append(name)
    if valid + invalid == 0:
        sys.exit(f"no cases under {root}")
    for name in invalid_read:
        print(f"read, but invalid: {name}")
    for name in valid_refused:
        print(f"refused, but valid: {name}")
    for name in different:
        print(f"read differently from its .json: {name}")
    print(f"crosscheck: {valid} valid texts, {agreed} read as their .json, {no_value} refused for inf or nan, "
          f"{len(valid_refused)} refused otherwise, {len(different)} read differently; {invalid} invalid texts, "
          f"{len(invalid_read)} of them read")
    if invalid_read or valid_refused or different:
        sys.exit(1)


if __name__ == "__main__":
    main()
