import decimal
import json
import math

__all__ = ["dumps", "dumps_float", "dumps_decimal"]


def dumps_float(x: float) -> str:
    if not math.isfinite(x) or (x == 0 and math.copysign(1.0, x) < 0):
        raise ValueError(f"{x} has no JSON text")
    return dumps_decimal(decimal.Decimal(float.__repr__(x)))


def dumps_decimal(d: decimal.Decimal) -> str:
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
    scaled = ds + "e" + str(exponent)
    scientific = ds[:1] + "." + ds[1:] + "e" + str(point - 1)
    whole = max(point, 1)
    if whole + 1 + max(-exponent, 1) <= min(len(scaled), len(scientific)):
        padded = "0" * (1 - point) + ds + "0" * (exponent + 1)
        return minus + padded[:whole] + "." + padded[whole:]
    return minus + (scaled if len(scaled) <= len(scientific) else scientific)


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
        for i, key in enumerate(sorted(v)):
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
    out: list = []
    _dump(v, out)
    return "".join(out)
