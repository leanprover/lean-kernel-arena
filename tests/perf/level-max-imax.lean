import Lean

/-!
The identity function from `Sort l` to `Sort r`, where `l` and `r` are the same
maximum of 50 levels `imax (max uᵢ uᵢ₊₁) (max vᵢ vᵢ₊₁)`, listed in opposite orders and
with the arguments of the inner `max`es swapped.

Built with `addDecl` so that the elaborator does not touch the levels.
-/
open Lean

def n : Nat := 50

def us : Array Level := Array.ofFn (n := n) fun i => .param (.mkSimple s!"u{i}")
def vs : Array Level := Array.ofFn (n := n) fun i => .param (.mkSimple s!"v{i}")

def maxOf (ls : List Level) : Level :=
  ls.dropLast.foldr mkLevelMax ls.getLast!

run_meta do
  let l := maxOf <| (List.range n).map fun i =>
    let j := (i + 1) % n
    mkLevelIMax (mkLevelMax us[i]! us[j]!) (mkLevelMax vs[i]! vs[j]!)
  let r := maxOf <| (List.range n).reverse.map fun i =>
    let j := (i + 1) % n
    mkLevelIMax (mkLevelMax us[j]! us[i]!) (mkLevelMax vs[j]! vs[i]!)
  addDecl <| .defnDecl {
    name := `level_max_imax
    levelParams := (us ++ vs).toList.map fun | .param p => p | _ => .anonymous
    type := .forallE `X (.sort l) (.sort r) .default
    value := .lam `X (.sort l) (.bvar 0) .default
    hints := .abbrev
    safety := .safe }
