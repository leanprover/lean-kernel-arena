#!/usr/bin/env python3
"""Generates the tests `nat-literals/*`: closed `Nat` operations on literals at machine-word
boundaries, where the official kernel computes natively.

Usage: `python3 gen.py`, writing `$OUT/good/<op>.ndjson` and `$OUT/bad/<name>.ndjson`.

The expected values are computed here, by Python's integers, and not by Lean, so the good
tests compare two implementations of big-number arithmetic. Every bad test claims the value
that one particular machine-arithmetic mistake would give, which `main` checks to differ
from the right one. `Good.lean` is checked by the Lean kernel when it is built; `Bad.lean`
asserts that the kernel rejects each statement before adding it unchecked.
"""
import json, math, os, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

W = 1 << 64
M = W - 1
A = 0x0123456789ABCDEF_FEDCBA9876543210   # 121 bits, both limbs in use
B = 0xF0F0F0F0F0F0F0F0_00FF00FF00FF00FF   # 128 bits

# name -> (Lean constant, meaning in Python)
OPS = {
    "add": ("Nat.add", lambda a, b: a + b),
    "sub": ("Nat.sub", lambda a, b: max(a - b, 0)),
    "mul": ("Nat.mul", lambda a, b: a * b),
    "div": ("Nat.div", lambda a, b: a // b if b else 0),
    "mod": ("Nat.mod", lambda a, b: a % b if b else a),
    "gcd": ("Nat.gcd", math.gcd),
    "pow": ("Nat.pow", lambda a, b: a ** b),
    "land": ("Nat.land", lambda a, b: a & b),
    "lor": ("Nat.lor", lambda a, b: a | b),
    "xor": ("Nat.xor", lambda a, b: a ^ b),
    "shiftLeft": ("Nat.shiftLeft", lambda a, b: a << b),
    "shiftRight": ("Nat.shiftRight", lambda a, b: a >> b),
    "beq": ("Nat.beq", lambda a, b: a == b),
    "ble": ("Nat.ble", lambda a, b: a <= b),
}

GOOD = {
    "add": [(0, 0), (M, 1), (1 << 63, 1 << 63), (M, M), (W * W - 1, 1), (A, B)],
    "sub": [(0, 5), (W, 1), (W, W + 1), (W * W, 1), (B, A), (A, B)],
    "mul": [(0, W), (1 << 32, 1 << 32), (M, M), (W, W), (A, B), (3, 1 << 63)],
    "div": [(7, 0), (0, 0), (W, 0), (W, 2), (W * W - 1, M), (B, A), (A, B), (W, W + 1), (A * B, B)],
    "mod": [(7, 0), (0, 0), (W, 0), (W, 3), (W * W - 1, M), (B, A), (A, B), (W, W), (A * B + 1, B)],
    "gcd": [(0, 0), (0, W), (W, 0), (M, W), (A * 6, B * 6), (1 << 200, 1 << 70), (W, 6)],
    "pow": [(0, 0), (0, 3), (W, 0), (2, 63), (2, 64), (3, 41), (M, 2), (W + 1, 3)],
    "land": [(0, W), (W, M), (A, B), (W + 5, 7), (W * W - 1, B)],
    "lor": [(0, W), (W, M), (A, B), (W * W, 1)],
    "xor": [(W, W), (W, M), (A, B), (W * W - 1, M), (W + 5, 5)],
    "shiftLeft": [(1, 0), (0, 64), (1, 63), (1, 64), (1, 65), (A, 64), (M, 1), (5, 128)],
    "shiftRight": [(W, 0), (W, 64), (W, 65), (M, 64), (A, 64), (A, 63), (B, 127), (B, 128), (7, 300)],
    "beq": [(0, 0), (M, W), (W, W), (W, 0), (W + 5, 5), (A, A), (A, A + W), (1 << 53, (1 << 53) + 1)],
    "ble": [(0, 0), (1, 0), (M, W), (W, M), (W, W), (W, 5), (5, W), (B, A), (A, B)],
}

def signed(x):
    x %= W
    return x - W if x >> 63 else x

P61 = (1 << 61) - 1

# name -> (operation or None for a bare literal, arguments, wrong value, the mistake)
BAD = {
    "add-wrap": ("add", (M, 1), 0, "adds modulo 2^64"),
    "add-double": ("add", (1 << 53, 1), 1 << 53, "adds in double-precision floating point"),
    "sub-wrap": ("sub", (0, 1), M, "subtracts modulo 2^64 rather than stopping at 0"),
    "mul-wrap": ("mul", (1 << 32, 1 << 32), 0, "multiplies modulo 2^64"),
    "mul-high-limb": ("mul", (W, W + 1), W, "drops the product of the high limbs"),
    "div-low-limb": ("div", (W * W, W + 1), 0, "divides the low limbs only"),
    "mod-zero": ("mod", (7, 0), 0, "takes `x % 0` to be `0`; in Lean it is `x`"),
    "gcd-zero": ("gcd", (0, 5), 0, "takes `gcd 0 n` to be `0`; it is `n`"),
    "pow-wrap": ("pow", (2, 64), 0, "computes the power modulo 2^64"),
    "pow-zero-zero": ("pow", (0, 0), 0, "takes `0 ^ 0` to be `0`; in Lean it is `1`"),
    "land-low-limb": ("land", (3 * W, W + 1), 0, "combines the low limbs only"),
    "lor-low-limb": ("lor", (W, 1), 1, "combines the low limbs only"),
    "xor-low-limb": ("xor", (W, 1), 1, "combines the low limbs only"),
    "shiftLeft-masked": ("shiftLeft", (1, 64), 1, "takes the shift count modulo 64, as x86 does"),
    "shiftLeft-dropped": ("shiftLeft", (1, 64), 0, "drops the bits shifted out of a 64-bit word"),
    "shiftRight-masked": ("shiftRight", (5, 64), 5, "takes the shift count modulo 64, as x86 does"),
    "shiftRight-arithmetic": ("shiftRight", (1 << 63, 63), M, "copies the sign bit of a signed word"),
    "beq-low-limb": ("beq", (W + 5, 5), True, "compares the low limbs only"),
    "ble-signed": ("ble", (1 << 63, 1), True, "compares as signed 64-bit integers"),
    "ble-low-limb": ("ble", (W, 1), True, "compares the low limbs only"),
    "lit-low-limb": (None, (W + 5,), 5, "keeps or compares only the low 64 bits of a literal"),
    "lit-high-limb": (None, (3 * W + 1,), 2 * W + 1, "compares only the low limb and the number of limbs"),
    "lit-double": (None, ((1 << 53) + 1,), 1 << 53, "reads a literal as a double-precision number"),
    "lit-mod-2pow61": (None, (P61 + 5,), 5,
                       "takes literals with equal hashes to be equal, with a hash modulo 2^61 - 1 "
                       "such as Python's"),
}

# Theorems exported before a test's own. con-leche and con-ron compare an operation that they
# compute natively with its specification, stated with the operations used here, and decline
# an export that has the operation without them.
CONTEXT = """theorem contextShift : And (Nat.ble 1 2 = true) (Nat.sub 5 3 = 2) := ⟨rfl, rfl⟩
theorem contextBitwise : And (Nat.add 1 (Nat.mul 2 3) = 7) (And (Nat.div 7 3 = 2) (Nat.mod 7 3 = 1)) :=
  ⟨rfl, rfl, rfl⟩"""

def context(op):
    if op in ("land", "lor", "xor"):
        return ["contextShift", "contextBitwise"]
    return ["contextShift"] if op == "shiftLeft" else []

def lit(v):
    return ("Bool.true" if v else "Bool.false") if isinstance(v, bool) else f"(nat_lit {v})"

def lhs(op, args):
    return lit(args[0]) if op is None else f"{OPS[op][0]} {lit(args[0])} {lit(args[1])}"

def bad_decl(name):
    return "bad_" + name.replace("-", "_")

def main():
    good = ["set_option maxRecDepth 100000", CONTEXT]
    for op, cases in GOOD.items():
        for i, args in enumerate(cases):
            v = OPS[op][1](*args)
            good.append(f"theorem good_{op}_{i} : {lhs(op, args)} = {lit(v)} := by exact rfl")
    bad = ["import BadDecl", CONTEXT]
    for name, (op, args, wrong, _) in BAD.items():
        right = args[0] if op is None else OPS[op][1](*args)
        assert type(right) is type(wrong) and right != wrong, name
        bad.append(f"add_bad {bad_decl(name)} : {lhs(op, args)} = {lit(wrong)}")
    Path("Good.lean").write_text("\n".join(good) + "\n")
    Path("Bad.lean").write_text("\n".join(bad) + "\n")

    def output(*args):
        return subprocess.run(args, check=True, capture_output=True, text=True).stdout.strip()

    lean, leanexport = output("elan", "which", "lean"), output("elan", "which", "leanexport")
    # Without LEAN_ABORT_ON_PANIC, a missing declaration makes `leanexport` panic, leave it out
    # and succeed.
    env = dict(os.environ, LEAN_PATH=output(lean, "--print-libdir") + ":.", LEAN_ABORT_ON_PANIC="1")
    for module in ("BadDecl", "Good", "Bad"):
        subprocess.run([lean, f"{module}.lean", "-o", f"{module}.olean"], check=True, env=env)

    def export(module, op, decls, kind, name, description):
        out = Path(os.environ["OUT"]) / kind
        out.mkdir(parents=True, exist_ok=True)
        with open(out / f"{name}.ndjson", "wb") as f:
            subprocess.run([leanexport, module, "--", *context(op), *decls], check=True, stdout=f,
                           env=env)
        (out / f"{name}.info.json").write_text(json.dumps({"description": description}))

    exports = []
    for op, cases in GOOD.items():
        exports.append(("Good", op, [f"good_{op}_{i}" for i in range(len(cases))], "good", op,
                        f"`{OPS[op][0]}` on {len(cases)} pairs of literals, at zero and around "
                        "2^64 and 2^128."))
    for name, (op, args, wrong, mistake) in BAD.items():
        w = str(wrong).lower() if isinstance(wrong, bool) else wrong
        left = str(args[0]) if op is None else f"{OPS[op][0]} {args[0]} {args[1]}"
        exports.append(("Bad", op, [bad_decl(name)], "bad", name,
                        f"The false equation `{left} = {w}`, proved by `Eq.refl` of the right "
                        f"side. Holds for a checker that {mistake}."))
    with ThreadPoolExecutor() as pool:
        list(pool.map(lambda e: export(*e), exports))

main()
