/-
Two applications of one constant, whose arguments are convertible. Does the
checker compare the arguments, or evaluate both applications?

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10.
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

theorem kernel_args_before_unfold :
    count (by (iterate 1000 apply N.S); exact N.O) =
      count (N.add (by (iterate 999 apply N.S); exact N.O) (N.S N.O)) := by rfl
