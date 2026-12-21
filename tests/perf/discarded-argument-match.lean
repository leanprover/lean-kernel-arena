/-
`discarded-argument.lean` with `count` and `N.add` written by structural
recursion instead of by applying `N.rec`. The convertibility problem is the
same; the definitions it unfolds now go through `brecOn`, which is what the
equation compiler produces for every recursive Lean function.

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10, where Rocq spends 0.14s and the paper's checker
5 × 10⁻⁶s.
-/

inductive N where
  | O : N
  | S : N → N

def N.add (a b : N) : N :=
  match a with
  | .O => b
  | .S a' => .S (N.add a' b)

def count (m : N) : N :=
  match m with
  | .O => .O
  | .S m' => N.add (count m') (.S .O)

def dropArg (_ : N) : N := N.O

theorem kernel_discarded_argument_match :
    dropArg (count (by (iterate 200 apply N.S); exact N.O)) =
      dropArg (count (by (iterate 201 apply N.S); exact N.O)) := by rfl
