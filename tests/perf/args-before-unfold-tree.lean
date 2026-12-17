/-
Mechanism: deciding the arguments of two applications of the same constant
convertible before unfolding that constant, at every node of a tree.

Write `#k` for the unary numeral `N.S (N.S (... N.O))` with k successors, and
`#k'` for the same numeral whose innermost `N.O` is the constant `c := N.O`.
`#k` and `#k'` are convertible at cost Θ(k).

`mk h p` builds a complete binary tree of height h:

  mk 0 p       = leaf p
  mk (h+1) p   = node (mk h (S p)) (mk h (T p))

Each `mk h` is its own definition, and the two children of a node extend its
payload by different constructors, so the 2^h nodes of the tree carry 2^h
different pairs of payloads.

The declaration compares

  mk d #n   with   mk d #n'

The two arguments of `mk d` are convertible at cost Θ(n), so the two
applications agree without `mk d` being unfolded. A checker that unfolds `mk d`
instead meets the same question once per node, each time about a pair it has
not seen, and pays Θ(n) at each of up to 2^d nodes. Running at d, d+4, d+8
separates the two behaviours as a cost that is constant in d against one that
grows exponentially in d.

The recursion depth reached is Θ(n).
-/
import Lean

open Lean Elab Command

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option debug.skipKernelTC true

inductive N where
  | O : N
  | S : N → N
  | T : N → N

inductive Tr where
  | leaf : N → Tr
  | node : Tr → Tr → Tr

def c : N := N.O

run_elab do
  let n := 20000
  let d := 12
  let nTy := mkConst ``N
  let trTy := mkConst ``Tr
  let mkName (h : Nat) : Name := .mkSimple s!"mk{h}"
  let ty := Expr.forallE `p nTy trTy .default
  Lean.addDecl (.defnDecl {
    name := mkName 0, levelParams := [], type := ty
    value := .lam `p nTy (mkApp (mkConst ``Tr.leaf) (.bvar 0)) .default
    hints := .regular 1, safety := .safe })
  for h in [1:d+1] do
    let prev := mkConst (mkName (h - 1))
    let body := mkApp2 (mkConst ``Tr.node)
      (mkApp prev (mkApp (mkConst ``N.S) (.bvar 0)))
      (mkApp prev (mkApp (mkConst ``N.T) (.bvar 0)))
    Lean.addDecl (.defnDecl {
      name := mkName h, levelParams := [], type := ty
      value := .lam `p nTy body .default
      hints := .regular (h + 1).toUInt32, safety := .safe })
  let num : Expr → Nat → Expr := fun base k => Id.run do
    let mut e := base
    for _ in [:k] do
      e := mkApp (mkConst ``N.S) e
    return e
  let top := mkConst (mkName d)
  let lhs := mkApp top (num (mkConst ``N.O) n)
  let rhs := mkApp top (num (mkConst ``c) n)
  Lean.addDecl (.thmDecl {
    name := `kernel_args_before_unfold_tree
    levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) trTy lhs rhs
    value := mkApp2 (mkConst ``Eq.refl [1]) trTy lhs
  })
