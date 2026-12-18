import argparse
import subprocess
import sys
import tempfile
import time
from pathlib import Path

KIB = 1 << 10
MIB = 1 << 20


def keys(n: int, ascending: bool) -> bytes:
    count = n // 80
    order = range(count) if ascending else range(count, 0, -1)
    return b"{" + b",".join(b'"' + b"p" * 64 + b"%010d" % i + b'":0' for i in order) + b"}"


def numbers(n: int) -> bytes:
    return b"[" + b",".join(b"%d" % i for i in range(n // 8)) + b"]"


def nesting(n: int) -> bytes:
    return b"[" + b",".join([b"[" * 999 + b"]" * 999] * max(1, n // 2000)) + b"]"


def pretty(n: int) -> bytes:
    return b"{\n" + b",\n".join(b'  "k%07d": [1, 2.50, "x"]' % i for i in range(n // 30)) + b"\n}\n"


LINE = b'{"a":[1,2,3],"b":"xyz"}\n'

FAMILIES = [
    ("a long string", 4 * MIB, lambda n: b'"' + b"a" * n + b'"', 0),
    ("a string of escapes", 4 * MIB, lambda n: b'"' + b"\\n\\u00e9\\ud83d\\ude00\\\\" * (n // 22) + b'"', 0),
    ("a string of UTF-8", 4 * MIB, lambda n: b'"' + "é€😀".encode() * (n // 9) + b'"', 0),
    ("nesting", 1 * MIB, nesting, 0),
    ("keys in reverse order", 4 * MIB, lambda n: keys(n, ascending=False), 0),
    ("numbers", 4 * MIB, numbers, 0),
    ("a long integer", 64 * KIB, lambda n: b"1" * n, 0),
    ("a decimal of zeros", 64 * KIB, lambda n: b"1." + b"0" * n, 0),
    ("a pretty-printed table", 4 * MIB, pretty, 0),
    ("lines", 4 * MIB, lambda n: LINE * (n // len(LINE)), 0),
    ("a line that fails at its end", 4 * MIB, lambda n: b'"' + b"a" * n + b'\x01"\n', 1),
    ("elements", 4 * MIB, lambda n: (b"\x1e" + LINE) * (n // (len(LINE) + 1)), 0),
]


def best(program: Path, text: Path, runs: int) -> tuple[float, int]:
    times, code = [], 0
    for _ in range(runs):
        with text.open("rb") as stdin:
            start = time.perf_counter()
            code = subprocess.run([str(program)], stdin=stdin, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL).returncode
            times.append(time.perf_counter() - start)
    return min(times), code


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--program", type=Path, default=Path(".lake/build/bin/exactjson"))
    parser.add_argument("--scale", type=float, default=1.0)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--limit", type=float, default=8.0)
    args = parser.parse_args()
    failed = 0
    print(f"{'family':32} {'n':>10} {'at n':>9} {'at 4n':>9} {'ratio':>6}")
    with tempfile.TemporaryDirectory() as scratch:
        for name, base, text, expected in FAMILIES:
            n = max(1, int(base * args.scale))
            measured = []
            for size in (n, 4 * n):
                path = Path(scratch) / "text"
                path.write_bytes(text(size))
                measured.append(best(args.program, path, args.runs))
            (small, small_code), (large, large_code) = measured
            ratio = large / small
            verdict = ""
            if small_code != expected or large_code != expected:
                verdict = f"FAILED: exit {small_code} and {large_code}, not {expected}"
            elif ratio > args.limit:
                verdict = f"SLOW: more than {args.limit:g} times"
            failed += bool(verdict)
            print(f"{name:32} {n:>10} {small:>8.3f}s {large:>8.3f}s {ratio:>6.1f} {verdict}", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
