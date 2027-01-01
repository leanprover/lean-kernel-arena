import Lean

/-!
A chain of 40 arrows, each starting in its own universe:

    PUnit.{u₀} → PUnit.{u₁} → ... → PUnit.{u₃₉} → PUnit.{v}

Its inferred type is `Sort (imax u₀ (imax u₁ (... (imax u₃₉ v))))`, and it is declared with the
equal type `Sort (imax (max u₀ u₁ ... u₃₉) v)`: both levels are `0` if `v` is, and the maximum of
all the parameters otherwise.
-/

open Lean Meta

set_option debug.skipKernelTC true

run_meta do
  let us := (List.range 40).map fun i => Name.mkSimple s!"u{i}"
  let v := .param `v
  let max := us.tail.foldl (fun l u => .max l (.param u)) (.param us.head!)
  let value := us.foldr (init := mkConst ``PUnit [v]) fun u body =>
    mkForall `x .default (mkConst ``PUnit [.param u]) body
  addDecl <| .defnDecl {
    name := `level_imax_chain
    levelParams := us ++ [`v]
    type := .sort (.imax max v)
    value
    hints := .opaque
    safety := .safe }
