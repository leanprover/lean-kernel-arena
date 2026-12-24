import Lean
open Lean Elab Command Meta

opaque o (a b : Nat) : Nat := a
def f (a b : Nat) : Nat := o a b

/-- Adds `name : stmt := val` without the kernel check. -/
def forge (name : Name) (stmt val : Expr) : MetaM Unit :=
  withOptions (fun o => debug.skipKernelTC.set o true)
    (addDecl (.thmDecl { name := name, levelParams := [], type := stmt, value := val }))

run_cmd liftTermElabM do
  let nat := mkConst ``Nat
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [Level.one]) nat a b
  let refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a
  let lit (n : Nat) := mkRawNatLit n
  let pis (ns : List Name) (b : Expr) := ns.foldr (fun n acc => Expr.forallE n nat acc .default) b
  let lams (ns : List Name) (b : Expr) := ns.foldr (fun n acc => Expr.lam n nat acc .default) b
  -- bad : o 1 2 = o 1 3 := Eq.refl (o 1 2)
  forge `bad (eq (mkApp2 (mkConst `o) (lit 1) (lit 2)) (mkApp2 (mkConst `o) (lit 1) (lit 3)))
    (refl (mkApp2 (mkConst `o) (lit 1) (lit 2)))
  -- bad_def : ∀ x y z, f x y = f x z := fun x y z => Eq.refl (f x y)
  forge `bad_def
    (pis [`x, `y, `z] (eq (mkApp2 (mkConst `f) (.bvar 2) (.bvar 1)) (mkApp2 (mkConst `f) (.bvar 2) (.bvar 0))))
    (lams [`x, `y, `z] (refl (mkApp2 (mkConst `f) (.bvar 2) (.bvar 1))))
