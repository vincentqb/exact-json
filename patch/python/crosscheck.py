"""Cross-check the patch package against json-patch-tests (https://github.com/json-patch/json-patch-tests).

    lake build ExactJSONPatch && python3 -I python/crosscheck.py SUITE...

Each SUITE is a file of json-patch-tests, such as its ``tests.json`` and ``spec_tests.json``: an array of cases, each
a document ``doc`` and a JSON Patch ``patch``, with the result ``expected`` of applying it or the ``error`` that
applying it gives, a ``comment``, and ``disabled`` when the case is not run. The script writes the cases out, a case to
a line, each document as the suite writes it: members in their order, a member twice where the suite has it twice,
and each number as its text. Then ``python/Crosscheck.lean`` runs them with ExactJSON's reader of JSON, the reader of
a patch and ``Value.patch``.

1. A case that expects a result is applied as expected when the patch makes it, by ``Value`` equality, so ``1`` and
   ``1.0`` differ.
2. A case that expects an error is refused when the JSON reader refuses its document or its patch, the patch is not
   read, or the patch fails.
3. A disabled case is skipped.
4. Any other case diverges, and is listed.

And for each case with an expected result, disabled or not, the diff of the document and the expected result, each
way, is the canonical diff (``Value.diffSpec``) and patches each into the other, and is empty for each and itself.
Lake is ``$LAKE`` when it is set.
"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent.parent


class Number:
    """A number, as its text in the suite."""

    def __init__(self, text):
        self.text = text


class Members:
    """The members of a table, in the suite's order, each as many times as the suite writes it."""

    def __init__(self, pairs):
        self.pairs = pairs


def no_constant(name):
    """Refuses NaN and Infinity, which are not JSON."""
    raise ValueError(f"{name} is not JSON")


def text(value):
    """The JSON text of a value of the suite, as the suite writes it."""
    if isinstance(value, Members):
        return "{" + ",".join(json.dumps(k) + ":" + text(v) for k, v in value.pairs) + "}"
    if isinstance(value, list):
        return "[" + ",".join(text(v) for v in value) + "]"
    if isinstance(value, Number):
        return value.text
    return json.dumps(value)


def cases(path):
    """The cases of the suite at ``path``, each as its name, its comment, and the line that ``Crosscheck.lean``
    reads."""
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
        name = f"{Path(path).name}#{index}"
        comment = fields.get("comment")
        expected = text(fields["expected"]) if "expected" in fields else None
        error = str(fields["error"]) if "error" in fields else None
        line = json.dumps([name, text(fields["doc"]), text(fields["patch"]), expected, error,
                           fields.get("disabled") is True])
        yield name, comment if isinstance(comment, str) else "", line


def run(lines):
    """The lines that ``Crosscheck.lean`` writes for the cases' lines, each split at its tabs."""
    with tempfile.TemporaryDirectory() as directory:
        written = Path(directory) / "cases.jsonl"
        written.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
        p = subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "--run", "python/Crosscheck.lean",
                            str(written)], cwd=PACKAGE, capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit(f"Crosscheck.lean fails: exit {p.returncode}, {p.stderr.strip()}")
    return [line.split("\t", 2) for line in p.stdout.splitlines()]


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: python3 -I python/crosscheck.py SUITE...")
    comments, lines = {}, []
    for path in sys.argv[1:]:
        for name, comment, line in cases(path):
            comments[name] = comment
            lines.append(line)
    counts = {"applied": 0, "refused": 0, "skipped": 0, "diverges": 0}
    diffs = {"holds": 0, "fails": 0}
    for name, kind, detail in run(lines):
        if kind == "diff":
            diffs[detail] += 1
            if detail == "fails":
                print(f"the diff fails: {name} ({comments[name]})")
        else:
            counts[kind] += 1
            if kind == "diverges":
                print(f"diverges: {name} ({comments[name]}): {detail}")
    print(f"crosscheck: {len(lines)} cases, {counts['applied']} applied as expected, {counts['refused']} errors "
          f"refused, {counts['skipped']} disabled cases skipped, {counts['diverges']} divergences; the diff is the "
          f"canonical diff and patches each document into its expected result and back in {diffs['holds']} of "
          f"{diffs['holds'] + diffs['fails']} cases")
    if sum(counts.values()) != len(lines):
        sys.exit("Crosscheck.lean did not run every case")
    if counts["diverges"] or diffs["fails"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
