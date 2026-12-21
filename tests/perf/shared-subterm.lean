/-
A term whose normal form has 2^n nodes and whose representation has n. Does
the checker consume it without expanding it?

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10.
-/
set_option maxRecDepth 1000000

inductive N where
  | O : N
  | S : N → N

inductive Tr where
  | leaf : Tr
  | node : Tr → Tr → Tr

-- The definitions below apply the recursor directly. Structural recursion
-- would compile through `brecOn`, whose course-of-values table dominates every
-- cost these tests are about: measured on `discarded-argument`, the `brecOn`
-- form costs 3074M instructions against 17M, and reorders the checkers under
-- test.
noncomputable def N.add (a b : N) : N :=
  N.rec (motive := fun _ => N) b (fun _ ih => N.S ih) a

noncomputable def perfect (k : N) (t : Tr) : Tr :=
  N.rec (motive := fun _ => Tr → Tr) (fun t => t) (fun _ ih => fun t => ih (Tr.node t t)) k t

noncomputable def ldepth (t : Tr) : N :=
  Tr.rec (motive := fun _ => N) N.O (fun _ _ ih _ => N.S ih) t

noncomputable def ldepth2 (t : Tr) : N :=
  Tr.rec (motive := fun _ => N) N.O (fun _ _ ih _ => N.add ih (N.S N.O)) t

theorem kernel_shared_subterm :
    ldepth (perfect (by (iterate 1000 apply N.S); exact N.O) Tr.leaf) =
      ldepth2 (perfect (by (iterate 1000 apply N.S); exact N.O) Tr.leaf) := by rfl
