#!/usr/bin/env python3
"""Compares two results.json files of the arena, checker by checker.

Usage:
    scripts/compare-results.py OLD NEW [--checker NAME]... [--test PREFIX]...
                               [--threshold FRACTION] [--min-instructions N]

OLD and NEW are paths or URLs of results.json files, such as the one the site
publishes (https://arena.lean-lang.org/results.json). Save the old file before
a change is deployed to compare it with the new one afterwards.

For each checker it prints
* its version and commit date, if they changed,
* how many of its results are correct, incorrect, errors and so on in NEW, and
  how that changed from OLD,
* every test whose result (status or correctness) changed, and the tests with a
  result in only one of the files (new or removed tests, or newly run ones),
* the tests whose instruction count changed by more than the threshold (20% by
  default), among those with at least --min-instructions in either file.

Instruction counts, unlike times, hardly depend on the machine that ran the
checker, so they show whether a checker got faster or slower. Results that are
the same in both files (e.g. reused by CI) are not shown.
"""
import argparse
import collections
import json
import sys
import urllib.request


def load(source: str) -> dict:
    if source.startswith(("http://", "https://")):
        with urllib.request.urlopen(source) as response:
            return json.load(response)
    with open(source) as f:
        return json.load(f)


def outcome(result: dict) -> str:
    return f"{result.get('status')}/{result.get('correctness')}"


def version(checker: dict | None) -> str:
    if checker is None:
        return "(absent)"
    parts = [str(checker.get("version") or checker.get("rev") or "?")]
    if checker.get("commit_date"):
        parts.append(f"of {checker['commit_date']}")
    return " ".join(parts)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("old", help="path or URL of the older results.json")
    parser.add_argument("new", help="path or URL of the newer results.json")
    parser.add_argument("--checker", action="append", default=[],
                        help="only this checker (may be repeated)")
    parser.add_argument("--test", action="append", default=[],
                        help="only tests starting with this prefix (may be repeated)")
    parser.add_argument("--threshold", type=float, default=0.2,
                        help="relative change in instructions to report (default: 0.2)")
    parser.add_argument("--min-instructions", type=float, default=1e9,
                        help="ignore tests below this many instructions in both files (default: 1e9)")
    args = parser.parse_args()

    old, new = load(args.old), load(args.new)

    def wanted(r: dict) -> bool:
        return ((not args.checker or r["checker"] in args.checker)
                and (not args.test or any(r["test"].startswith(p) for p in args.test)))

    old_results = {(r["checker"], r["test"]): r for r in old["results"] if wanted(r)}
    new_results = {(r["checker"], r["test"]): r for r in new["results"] if wanted(r)}
    old_checkers = {c["name"]: c for c in old.get("checkers", [])}
    new_checkers = {c["name"]: c for c in new.get("checkers", [])}

    names = sorted({c for c, _ in old_results} | {c for c, _ in new_results})
    for name in names:
        print(f"== {name}")
        old_v, new_v = version(old_checkers.get(name)), version(new_checkers.get(name))
        if old_v != new_v:
            print(f"   version: {old_v} -> {new_v}")

        olds = {t: r for (c, t), r in old_results.items() if c == name}
        news = {t: r for (c, t), r in new_results.items() if c == name}
        old_count = collections.Counter(r.get("correctness") for r in olds.values())
        new_count = collections.Counter(r.get("correctness") for r in news.values())
        counts = []
        for k in sorted(set(old_count) | set(new_count), key=str):
            delta = new_count[k] - old_count[k]
            counts.append(f"{k} {new_count[k]}" + (f" ({delta:+d})" if delta else ""))
        print("   " + ", ".join(counts))

        for test in sorted(set(olds) | set(news)):
            o, n = olds.get(test), news.get(test)
            if o is None:
                if n.get("correctness") not in ("correct", "either"):
                    print(f"   new:     {test}: {outcome(n)}")
            elif n is None:
                print(f"   removed: {test} (was {outcome(o)})")
            elif outcome(o) != outcome(n):
                print(f"   changed: {test}: {outcome(o)} -> {outcome(n)}")

        perf = []
        for test in sorted(set(olds) & set(news)):
            a = float(olds[test].get("instructions") or 0)
            b = float(news[test].get("instructions") or 0)
            if max(a, b) < args.min_instructions or a == 0 or b == 0:
                continue
            if abs(b - a) / a > args.threshold:
                perf.append((b / a, test, a, b))
        for ratio, test, a, b in sorted(perf, reverse=True):
            print(f"   instructions: {test}: {a / 1e9:.1f}G -> {b / 1e9:.1f}G ({ratio:.2f}x)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
