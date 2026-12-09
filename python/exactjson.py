r"""Canonical JSON in Python, standard library only: a second implementation of the writer.

Canonical text is JSON, and ``json.loads`` reads it as usual. ``dumps`` writes it, byte for byte
as the Lean library does: no whitespace, keys in code point order, integers without a point,
floats but -0.0 as the decimal of the shortest digits that read back, ``decimal.Decimal``
exactly, a decimal as its digits without trailing zeros, each once, with a point among them or at
their edge where its exponent puts it and a 0 on a side with no digit, and otherwise followed by
``e`` and its exponent, and no sign on a zero, JSON's escapes for ``"``, ``\`` and the C0 controls
plus ``\uXXXX`` for DEL, the C1 controls and U+2028/U+2029, and ``None`` as ``null``. The test
suite uses it as an independent oracle (CPython's ``repr`` gives the float digits).
"""

import decimal
import json
import math

__all__ = ["dumps", "dumps_float", "dumps_decimal"]


def dumps_float(x: float) -> str:
    """The canonical text of a finite float: that of the decimal of its shortest round-trip digits.

    -0.0 has none, as a decimal zero has no sign; ``x + 0.0`` is +0.0 for it."""
    if not math.isfinite(x) or (x == 0 and math.copysign(1.0, x) < 0):
        raise ValueError(f"{x} has no JSON text")
    # float.__repr__, not repr: a subclass (numpy's float64) may print otherwise, as json does
    return dumps_decimal(decimal.Decimal(float.__repr__(x)))  # shortest round-trip digits


def dumps_decimal(d: decimal.Decimal) -> str:
    """The canonical text of a finite decimal: its digits without trailing zeros, each once, with a point
    among them or at their edge where its exponent puts it and a 0 on a side with no digit (0.5, 1.0,
    37.7749), and otherwise followed by e and its exponent (1e1, 5e-2, 625e-4); 0.0 for a zero of
    either sign."""
    if not d.is_finite():
        raise ValueError(f"{d} has no JSON text")
    sign, digits, exponent = d.as_tuple()
    ds = "".join(map(str, digits)).lstrip("0")
    if not ds:
        return "0.0"
    stripped = ds.rstrip("0")
    exponent += len(ds) - len(stripped)
    ds = stripped
    minus = "-" if sign else ""
    point = len(ds) + exponent
    if 0 <= point and exponent <= 0:
        return minus + (ds[:point] or "0") + "." + (ds[point:] or "0")
    return minus + ds + "e" + str(exponent)


_ESCAPED = {c: f"\\u{c:04x}" for c in [*range(0x7F, 0xA0), 0x2028, 0x2029]}


def _string(s: str) -> str:
    text = json.dumps(s, ensure_ascii=False).translate(_ESCAPED)
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        raise ValueError("a string holds an unpaired surrogate") from None
    return text


def _dump(v, out: list) -> None:
    if v is None:
        out.append("null")
    elif isinstance(v, bool):
        out.append("true" if v else "false")
    elif isinstance(v, int):
        out.append(int.__repr__(v))
    elif isinstance(v, float):
        out.append(dumps_float(v))
    elif isinstance(v, decimal.Decimal):
        out.append(dumps_decimal(v))
    elif isinstance(v, str):
        out.append(_string(v))
    elif isinstance(v, (list, tuple)):
        out.append("[")
        for i, item in enumerate(v):
            if i:
                out.append(",")
            _dump(item, out)
        out.append("]")
    elif isinstance(v, dict):
        out.append("{")
        for i, key in enumerate(sorted(v)):  # code point order, as Lean's String order
            if not isinstance(key, str):
                raise TypeError(f"table keys are strings, not {type(key).__name__}")
            if i:
                out.append(",")
            out.append(_string(key))
            out.append(":")
            _dump(v[key], out)
        out.append("}")
    else:
        raise TypeError(f"no canonical JSON for {type(v).__name__}")


def dumps(v) -> str:
    """The canonical text of ``v`` (one line, without its line feed)."""
    out: list = []
    _dump(v, out)
    return "".join(out)
