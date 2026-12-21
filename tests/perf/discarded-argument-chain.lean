/-
Mechanism: comparing the arguments of two applications of the same constant
at every step of an unfold chain whose last constant discards them.

Write `#m` for the unary numeral `N.S (N.S (... N.O))` with m successors.
`rep m` builds `#m` one successor per recursor step and `rep2 m` builds
`#(2m)` two successors per step, so `rep M` and `rep2 (M/2 + 1)` differ only
in their last two successors, and deciding them unequal costs Θ(M).

`f i x := f (i+1) (N.S x)` for i < L, and `f L x := Box.box N.O`. The
declaration compares

  f 0 (rep M)   with   f 0 (rep2 (M/2 + 1))

Unfolding the chain answers in Θ(L). A checker that compares the arguments
of each `f i` before unfolding it spends Θ(M) on each of the L comparisons,
and a checker that bounds each comparison by a budget B spends Θ(L·min(B, M)).
Running at M, 2M, 4M separates a cost that is constant in M from one that
grows linearly with it.
-/
import Lean

open Lean Elab Command

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option debug.skipKernelTC true

inductive N where
  | O : N
  | S : N → N

inductive Box where
  | box : N → Box

noncomputable def rep (m : Nat) : N :=
  Nat.rec (motive := fun _ => N) N.O (fun _ ih => N.S ih) m

noncomputable def rep2 (m : Nat) : N :=
  Nat.rec (motive := fun _ => N) N.O (fun _ ih => N.S (N.S ih)) m

def f128 (_ : N) : Box := Box.box N.O

run_cmd do
  let f (i : Nat) := mkIdent (.mkSimple s!"f{i}")
  for j in [:128] do
    let i := 127 - j
    elabCommand (← `(def $(f i) (x : N) : Box := $(f (i + 1)) (N.S x)))

attribute [local irreducible] rep rep2

theorem kernel_discarded_argument_chain :
    f0 (rep (nat_lit 1048576)) = f0 (rep2 (nat_lit 524289)) := by rfl
