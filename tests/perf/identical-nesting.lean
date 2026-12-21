/-
Both sides are the same deeply nested term. Does the checker notice before it
starts unfolding?

From Courant and Leroy, "A Lazy, Concurrent Convertibility Checker",
POPL 2026, section 10, where Rocq spends 2 × 10⁻⁵s and the paper's checker
0.15s, its largest loss to Rocq.
-/

inductive N where
  | O : N
  | S : N → N

def f0 (x : N) : N := x
def f1 (x : N) : N := f0 (f0 x)
def f2 (x : N) : N := f1 (f1 x)
def f3 (x : N) : N := f2 (f2 x)
def f4 (x : N) : N := f3 (f3 x)

theorem kernel_identical_nesting :
    (by (iterate 30 apply f4); exact N.O : N) =
      (by (iterate 30 apply f4); exact N.O : N) := by rfl
