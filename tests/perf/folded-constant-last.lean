/-
One constant application occurring twice in a problem, once plain and once
under a function that forces it. Here the plain occurrence comes first;
`folded-constant-first.lean` swaps them, and the ratio between the two files
is what a checker pays when the forced copy is reduced before the plain pair
is compared.

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10, where the two orders cost Rocq 3 × 10⁻⁵s and 0.078s.
-/
set_option maxRecDepth 1000000

inductive N where
  | O : N
  | S : N → N

-- The definitions below apply the recursor directly. Structural recursion
-- would compile through `brecOn`, whose course-of-values table dominates every
-- cost these tests are about: measured on `discarded-argument`, the `brecOn`
-- form costs 3074M instructions against 17M, and reorders the checkers under
-- test.
noncomputable def N.add (a b : N) : N :=
  N.rec (motive := fun _ => N) b (fun _ ih => N.S ih) a

noncomputable def count (m : N) : N :=
  N.rec (motive := fun _ => N) N.O (fun _ ih => N.add ih (N.S N.O)) m

noncomputable def isZero (m : N) : Bool :=
  N.rec (motive := fun _ => Bool) true (fun _ _ => false) m

noncomputable def tagged (m : N) : N × Bool := (m, isZero m)

theorem kernel_folded_constant_last :
    tagged (count (by (iterate 1000 apply N.S); exact N.O)) =
      (count (by (iterate 1000 apply N.S); exact N.O), false) := by rfl
