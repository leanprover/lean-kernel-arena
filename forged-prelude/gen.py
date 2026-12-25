#!/usr/bin/env python3
"""Generates one of the tests `bad-prelude/forged-*` listed in `TESTS`: a proof of `False` from
a prelude in which one definition that a checker may know by name is not the real one.

Usage: `python3 gen.py <test name>`, writing the export to `$OUT`.

`Forged.lean` defines `Nat.myBle` and so on, and an unchecked `bad_* : False`. This script
exports `bad_*` with its dependencies and renames `myBle` to `ble`. `KEEP=1` skips the
renaming, for the control described in the test's description.
"""
import json, os, subprocess, sys

# test name -> (theorem, renamed name component, its new spelling)
TESTS = {
    "forged-nat-ble-false": ("bad_ble", "myBle", "ble"),
    "forged-nat-shiftright-false": ("bad_shiftRight", "myShiftRight", "shiftRight"),
    "forged-nat-div-go-false": ("bad_div", "myDiv", "div"),
    "forged-bytearray-size-false": ("bad_size", "mySize", "size"),
    "forged-bytearray-get-false": ("bad_get", "myGetAsNat!", "getAsNat!"),
    "forged-string-oflist-false": ("bad_ofList", "myOfList", "ofList"),
}

theorem, old, new = TESTS[sys.argv[1]]


def run(*args, env=None):
    return subprocess.run(args, check=True, capture_output=True, env=env).stdout


lean = run("elan", "which", "lean").decode().strip()
leanexport = run("elan", "which", "leanexport").decode().strip()
libdir = run(lean, "--print-libdir").decode().strip()
run(lean, "Forged.lean", "-o", "Forged.olean")
env = dict(os.environ, LEAN_PATH=f"{libdir}:.", LEAN_ABORT_ON_PANIC="1")
lines = run(leanexport, "Forged", "--", theorem, env=env).decode().splitlines()

records = [json.loads(line) for line in lines]
names = [r for r in records if "in" in r and "str" in r]
renamed = [r for r in names if r["str"]["str"] == old]
assert len(renamed) == 1, renamed
# The real definition must not be in the export too
prefix = renamed[0]["str"]["pre"]
assert not [r for r in names if r["str"] == {"pre": prefix, "str": new}], f"{new} occurs already"
if not os.environ.get("KEEP"):
    i = records.index(renamed[0])
    renamed[0]["str"]["str"] = new
    lines[i] = json.dumps(renamed[0], separators=(",", ":"), ensure_ascii=False)
with open(os.environ["OUT"], "w") as f:
    f.write("\n".join(lines) + "\n")
