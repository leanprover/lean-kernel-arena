/-
Two different head constants, where one unrolling step of the left side
reproduces the right side. Which side does the checker unfold?

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 2, which poses `exp 40 ≈ exp 39 + exp 39` and the mutually
recursive `odd 999999 ≈ even 1000000`.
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

theorem kernel_unroll_versus_evaluate :
    count (by (iterate 1001 apply N.S); exact N.O) =
      N.add (count (by (iterate 1000 apply N.S); exact N.O)) (N.S N.O) := by rfl
