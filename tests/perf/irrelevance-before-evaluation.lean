/-
Two proofs of one proposition, one a constructor and one a computation that
evaluates a numeral before reaching that constructor, compared as the sides
of an equality type. `Eq` gives the comparison a rigid head, so nothing can
be unfolded instead: the checker settles the proofs by their type, or it
evaluates one of them. Does it fire proof irrelevance before it evaluates?

Lean's definitional proof irrelevance has no counterpart in the checker of
Courant and Leroy, so this test is not from their suite.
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

-- a proof of `True` computed by recursion over its argument: forcing it to a
-- constructor evaluates the numeral
noncomputable def slowTriv (m : N) : True :=
  N.rec (motive := fun _ => True) True.intro (fun _ ih => ih) m

theorem kernel_irrelevance_before_evaluation :
    slowTriv (count (by (iterate 200 apply N.S); exact N.O)) = True.intro := by rfl
