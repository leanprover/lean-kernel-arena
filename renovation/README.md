# Kernel Renovation Test Cases

This directory contains small test cases for the kernel renovation
([Lean issue #14977](https://github.com/leanprover/lean4/issues/14977)).

Most of them are about the per-inductive feature flags that
[Lean PR #16595](https://github.com/leanprover/lean4/pull/16595) adds to the kernel and to the
export format (version 3.2.0): `isImpredicative`, `isK`, `hasProjections`, `hasEta` and
`hasLargeElim` on each object in `inductive.types` (which no longer has `isReflexive`).
The flags are inputs to the kernel. A checker checks that each flag is allowed for the
declaration and rejects it if not; it must not recompute the flags. Each of these tests
exercises one flag and one of its conditions.

The others are about the other changes of the renovation:

* complete comparison of universe levels
  ([Lean PR #15198](https://github.com/leanprover/lean4/pull/15198));
* eta for unit-like types ([Lean PR #15372](https://github.com/leanprover/lean4/pull/15372),
  relanded as [Lean PR #16896](https://github.com/leanprover/lean4/pull/16896));
* eta for the major premise of a recursor
  ([Lean PR #15371](https://github.com/leanprover/lean4/pull/15371)), and for partial
  applications of constructors and recursors
  ([Lean PRs #15373](https://github.com/leanprover/lean4/pull/15373) and
  [#15374](https://github.com/leanprover/lean4/pull/15374));
* `Quot` living in `Sort (max 1 u)` rather than `Sort u`, so that quotients of propositions are
  types ([Lean PR #15023](https://github.com/leanprover/lean4/pull/15023), merged as part of
  Lean PR #16595);
* byte array literals `b"…"` and their reduction, and the export of their bytes as lowercase
  hexadecimal ([Lean PR #16917](https://github.com/leanprover/lean4/pull/16917)).

The tests are written out like the tutorial tests, with the exporter that ships with the
toolchain.

## Toolchain

The project is pinned to `nightly-2026-12-11`, the first nightly release with Lean PRs #16595,
#16917 and [#17122](https://github.com/leanprover/lean4/pull/17122) (which fixes `leanchecker`'s
replay of declarations that use byte array literals). The generator checks that its kernel accepts every good test and rejects every bad one. Some tests of how a
checker reads the export (`good_edited_thm`, `bad_edited_thm`) are written out from a good
declaration and then edited.

A test of a change that the toolchain does not have yet can be added with `ahead_good_thm`,
which adds it without the kernel checking it, and warns once the kernel accepts it. There are no
such tests at the moment.
