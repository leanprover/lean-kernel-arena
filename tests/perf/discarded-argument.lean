/-
Two applications of a constant that ignores its argument. Does the checker
unfold the constant, or compare the arguments first?

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10, where Rocq spends 0.14s and the paper's checker
5 × 10⁻⁶s.
-/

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

def dropArg (_ : N) : N := N.O

theorem kernel_discarded_argument :
    dropArg (count (by (iterate 200 apply N.S); exact N.O)) =
      dropArg (count (by (iterate 201 apply N.S); exact N.O)) := by rfl
