/-
One constant application occurring twice in a problem, once plain and once
under a function that forces it. Here the forcing component comes first, so a
checker visiting components in order reduces the application before comparing
the plain occurrences; `folded-constant-last.lean` swaps them.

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

noncomputable def tagged (m : N) : Bool × N := (isZero m, m)

theorem kernel_folded_constant_first :
    tagged (count (by (iterate 1000 apply N.S); exact N.O)) =
      (false, count (by (iterate 1000 apply N.S); exact N.O)) := by rfl
