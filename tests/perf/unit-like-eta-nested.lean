import Lean

/-!
A unit-like structure with a binary tree of nested unit-like fields.

`S (k+1)` has two fields of type `S k`, and `S 0` has one field of type `Unit`. Deciding that
`S n` is unit-like visits the 2^n leaves, unless the answer for `S k` is remembered.
-/

open Lean Elab Command Meta

set_option maxRecDepth 100000
set_option debug.skipKernelTC true

structure S0 where
  u : Unit

run_cmd do
  for k in [:22] do
    elabCommand (← `(structure $(mkIdent (.mkSimple s!"S{k+1}")) where
      a : $(mkIdent (.mkSimple s!"S{k}"))
      b : $(mkIdent (.mkSimple s!"S{k}"))))

run_meta do
  let ty := mkConst `S22
  withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y => do
    let type ← mkForallFVars #[x, y] (mkApp3 (mkConst ``Eq [1]) ty x y)
    let value ← mkLambdaFVars #[x, y] (mkApp2 (mkConst ``Eq.refl [1]) ty x)
    addDecl (.thmDecl { name := `unit_like_eta_nested, levelParams := [], type, value })
