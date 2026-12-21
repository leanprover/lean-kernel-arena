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

def mk0 (p : N) : Tr := Tr.leaf p

run_cmd do
  let mk (h : Nat) := mkIdent (.mkSimple s!"mk{h}")
  for h in [:12] do
    elabCommand (← `(def $(mk (h + 1)) (p : N) : Tr :=
      Tr.node ($(mk h) (N.S p)) ($(mk h) (N.T p))))

theorem kernel_args_before_unfold_tree :
    mk12 (by (iterate 20000 apply N.S); exact N.O) =
      mk12 (by (iterate 20000 apply N.S); exact c) := by rfl
