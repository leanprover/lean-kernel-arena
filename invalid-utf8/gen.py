#!/usr/bin/env python3
"""Generates one of the tests `other/str-*`: an export of a theorem equating two string
literals, either one that is not valid Unicode text, which a checker must reject, or two
JSON spellings of the same string, which a checker must accept. (The tests
`other/name-*` are stored.)

Usage: `python3 gen.py <test name>`, writing the export to `$OUT`.

A Lean `String` is a sequence of `Char`s, and a `Char` is a Unicode scalar value: a code
point below 0x110000 that is not a surrogate (0xD800 to 0xDFFF). So a string literal
in an export must be valid UTF-8 and must not denote a surrogate, neither as raw
UTF-8 bytes nor as a JSON escape such as `\\ud800`. A JSON escape of a surrogate pair,
such as `\\ud83d\\ude00`, denotes a single code point (here U+1F600) and is fine.

The exports start from `Lit.lean`, exported with the toolchain's own `leanexport`:
`s : "a" = "a" := rfl` becomes `s : lhs = rhs := rfl` (see `str_test`). Where the left
and right side get different literals, the proof `rfl` only works if a checker takes
them to be equal, as a lenient decoder does that maps them both to U+FFFD.

An export with a string literal is about 0.5 MB, which is why these tests are generated
rather than stored.
"""
import json, os, subprocess, sys

# For a string literal test: the new left side, and the new right side (`None` to keep
# the same literal on both sides), as raw bytes of JSON string bodies.
STR_TESTS = {
    "str-lone-surrogates": (rb"\ud800", rb"\ud801"),
    "str-lone-surrogate": (rb"\ud800", None),
    "str-utf8-surrogates": (b"\xed\xa0\x80", b"\xed\xa0\x81"),
    "str-cesu8-surrogate-pair": (b"\xed\xa0\xbd\xed\xb8\x80", "\U0001F600".encode()),
    "str-invalid-bytes": (b"\xff", b"\xfe"),
    "str-overlong": (b"\xc1\x81", b"A"),
    "str-lone-low-surrogates": (rb"\ude00", rb"\ude01"),
    "str-reversed-surrogate-pair": (rb"\ude00\ud83d", rb"\ude01\ud83d"),
    "str-nul": (rb"a\u0000b", b"a"),
    # Good tests: two spellings of the same string
    "str-escape-bmp": (rb"\u00e9\u20AC", "\u00e9\u20ac".encode()),
    "str-escape-surrogate-pair": (rb"\ud83d\ude00", "\U0001F600".encode()),
    "str-escape-short": (rb'\"\\\/\b\f\n\r\t', rb"\u0022\u005C/\u0008\u000C\u000a\u000d\u0009"),
}

test = sys.argv[1]
if test not in STR_TESTS:
    sys.exit(f"unknown test {test}")


def run(*args, env=None):
    return subprocess.run(args, check=True, capture_output=True, env=env).stdout


lean = run("elan", "which", "lean").decode().strip()
leanexport = run("elan", "which", "leanexport").decode().strip()
libdir = run(lean, "--print-libdir").decode().strip()
run(lean, "Lit.lean", "-o", "Lit.olean")
env = dict(os.environ, LEAN_PATH=f"{libdir}:.")


def line_of(lines, key, pred):
    """The index and the parsed record of the first line with `key` satisfying `pred`."""
    for i, l in enumerate(lines):
        o = json.loads(l) if l else {}
        if key in o and pred(o):
            return i, o
    sys.exit(f"no {key} line found")


def str_test(lhs, rhs):
    """`s : lhs = rhs := rfl`, or `s : lhs = lhs := rfl` if `rhs` is `None`.

    The export of `d` and `s` already has both literals `"a"` and `"b"` and the term
    `"a" = "b"`, the value of `d`, which comes first. So the theorem can get that term as
    its type, and the literals can be changed in place, without adding expressions or
    changing their ids."""
    lines = run(leanexport, "Lit", "--", "d", "s", env=env).split(b"\n")
    ia, a = line_of(lines, "strVal", lambda o: o["strVal"] == "a")
    ib, b = line_of(lines, "strVal", lambda o: o["strVal"] == "b")
    _, dname = line_of(lines, "str", lambda o: o["str"] == {"pre": 0, "str": "d"})
    idef, d = line_of(lines, "def", lambda o: o["def"]["name"] == dname["in"])
    _, sname = line_of(lines, "str", lambda o: o["str"] == {"pre": 0, "str": "s"})
    ithm, t = line_of(lines, "thm", lambda o: o["thm"]["name"] == sname["in"])
    assert idef < ithm
    lines[ia] = b'{"ie":%d,"strVal":"' % a["ie"] + lhs + b'"}'
    if rhs is not None:
        lines[ib] = b'{"ie":%d,"strVal":"' % b["ie"] + rhs + b'"}'
        t["thm"]["type"] = d["def"]["value"]
        lines[ithm] = json.dumps(t, separators=(",", ":")).encode()
    return lines


lines = str_test(*STR_TESTS[test])
with open(os.environ["OUT"], "wb") as f:
    f.write(b"\n".join(lines))
