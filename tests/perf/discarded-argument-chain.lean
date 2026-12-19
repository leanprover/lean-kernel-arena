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

run_elab do
  let m := 1 <<< 20
  let l := 128
  let nTy := mkConst ``N
  let ty := Expr.forallE `x nTy (mkConst ``Box) .default
  let fName (i : Nat) : Name := .mkSimple s!"f{i}"
  Lean.addDecl (.defnDecl {
    name := fName l, levelParams := [], type := ty
    value := .lam `x nTy (mkApp (mkConst ``Box.box) (mkConst ``N.O)) .default
    hints := .regular 1, safety := .safe })
  for j in [0:l] do
    let i := l - 1 - j
    Lean.addDecl (.defnDecl {
      name := fName i, levelParams := [], type := ty
      value := .lam `x nTy (mkApp (mkConst (fName (i+1))) (mkApp (mkConst ``N.S) (.bvar 0))) .default
      hints := .regular (l - i + 1).toUInt32, safety := .safe })
  let lhs := mkApp (mkConst (fName 0)) (mkApp (mkConst ``rep) (mkRawNatLit m))
  let rhs := mkApp (mkConst (fName 0)) (mkApp (mkConst ``rep2) (mkRawNatLit (m / 2 + 1)))
  Lean.addDecl (.thmDecl {
    name := `kernel_discarded_argument_chain
    levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Box) lhs rhs
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Box) lhs
  })
