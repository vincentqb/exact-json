import json
import subprocess
import sys
from pathlib import Path

EXE = Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "exactjson"


class Number:

    def __init__(self, text):
        self.text = text


class Members:

    def __init__(self, pairs):
        self.pairs = pairs


def no_constant(name):
    raise ValueError(f"{name} is not JSON")


def text(value):
    if isinstance(value, Members):
        return "{" + ",".join(json.dumps(k) + ":" + text(v) for k, v in value.pairs) + "}"
    if isinstance(value, list):
        return "[" + ",".join(text(v) for v in value) + "]"
    if isinstance(value, Number):
        return value.text
    return json.dumps(value)


def cases(path):
    with open(path, encoding="utf-8") as suite:
        listed = json.load(suite, object_pairs_hook=Members, parse_float=Number, parse_int=Number,
                           parse_constant=no_constant)
    if not isinstance(listed, list):
        sys.exit(f"{path} is not an array of cases")
    for index, case in enumerate(listed):
        if not isinstance(case, Members):
            sys.exit(f"case {index} of {path} is not a table")
        fields = dict(case.pairs)
        if "doc" not in fields or "patch" not in fields:
            sys.exit(f"case {index} of {path} has no doc or no patch")
        comment = fields.get("comment")
        yield (f"{Path(path).name}#{index}", comment if isinstance(comment, str) else "", text(fields["doc"]),
               text(fields["patch"]), text(fields["expected"]) if "expected" in fields else None,
               str(fields["error"]) if "error" in fields else None, fields.get("disabled") is True)


def patch_line(doc, patch):
    return '{"doc":' + doc + ',"patch":' + patch + "}"


def diff_line(a, b):
    return '{"from":' + a + ',"to":' + b + "}"


def run(lines):
    p = subprocess.run([str(EXE), "patch"], input="".join(line + "\n" for line in lines).encode(),
                       capture_output=True)
    if p.returncode not in (0, 1):
        sys.exit(f"exactjson patch fails: exit {p.returncode}, {p.stderr.decode().strip()}")
    reports = {}
    for report in p.stderr.decode().splitlines():
        number, _, why = report.removeprefix("exactjson patch: part ").partition(": ")
        if not number.isdigit():
            sys.exit(f"exactjson patch reports {report!r}")
        reports[int(number)] = why
    written = iter(p.stdout.decode().split("\n")[:-1])
    made = [(None, reports[n]) if n in reports else (next(written, None), None) for n in range(1, len(lines) + 1)]
    if next(written, None) is not None or any(out is None and why is None for out, why in made):
        sys.exit("exactjson patch does not write or report each line once")
    return made


def outcome(made, canonical, error):
    out, why = made
    if out is None:
        return ("refused", why) if error is not None else ("diverges", why)
    if canonical is None:
        return ("diverges", f"makes {out}, where an error is expected") if error is not None else ("applied", out)
    expected, refused = canonical
    if expected is None:
        return "diverges", f"the JSON reader refuses the expected result: {refused}"
    return ("applied", out) if out == expected else ("diverges", f"makes {out}, not {expected}")


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: python3 -I python/crosscheck_patch.py SUITE...")
    listed = [case for path in sys.argv[1:] for case in cases(path)]
    lines = []
    for _, _, doc, patch, expected, _, _ in listed:
        lines.append(patch_line(doc, patch))
        if expected is not None:
            lines += [patch_line(doc, "[]"), patch_line(expected, "[]"), diff_line(doc, expected),
                      diff_line(expected, doc), diff_line(doc, doc), diff_line(expected, expected)]
    made = iter(run(lines))
    counts = {"applied": 0, "refused": 0, "skipped": 0, "diverges": 0}
    diffs = {"holds": 0, "fails": 0}
    back, checks = [], []
    for name, comment, _, _, expected, error, disabled in listed:
        line = next(made)
        if expected is not None:
            doc, result, there, again, itself, itself_too = (next(made) for _ in range(6))
        kind, detail = ("skipped", "") if disabled else outcome(line, result if expected is not None else None, error)
        counts[kind] += 1
        if kind == "diverges":
            print(f"diverges: {name} ({comment}): {detail}")
        if expected is not None:
            texts = [doc[0], result[0], there[0], again[0]]
            if None in texts or itself[0] != "[]" or itself_too[0] != "[]":
                diffs["fails"] += 1
                print(f"the diff fails: {name} ({comment})")
            else:
                back += [patch_line(doc[0], there[0]), patch_line(result[0], again[0])]
                checks.append((name, comment, result[0], doc[0]))
    made = iter(run(back))
    for name, comment, result, doc in checks:
        if (next(made)[0], next(made)[0]) == (result, doc):
            diffs["holds"] += 1
        else:
            diffs["fails"] += 1
            print(f"the diff fails: {name} ({comment})")
    print(f"crosscheck: {len(listed)} cases, {counts['applied']} applied as expected, {counts['refused']} errors "
          f"refused, {counts['skipped']} disabled cases skipped, {counts['diverges']} divergences; the diff patches "
          f"each document into its expected result and back, and is empty for each and itself, in {diffs['holds']} "
          f"of {diffs['holds'] + diffs['fails']} cases")
    if counts["diverges"] or diffs["fails"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
