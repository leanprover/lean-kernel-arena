import Lean

/-!
Nested unit-like structures in which the types of the later fields mention the first field.

`T 0` is `Unit`, and `T (n+1)` has the fields `x : T n`, `y : K₁ (T n) x` and `z : K₂ (T n) x`, where
`K₁` and `K₂` ignore their second argument, so all three fields are of type `T n`. See
`unit-like-eta-nested` for the same without the dependency.
-/

open Lean Meta

structure Triple (A : Type) (B C : A → Type) : Type where
  x : A
  y : B x
  z : C x

def K₁ (A : Type) (_ : A) : Type := A
def K₂ (A : Type) (_ : A) : Type := A

def T : Nat → Type
  | 0 => Unit
  | n+1 => Triple (T n) (K₁ (T n)) (K₂ (T n))

set_option debug.skipKernelTC true

run_meta do
  let ty := mkApp (mkConst ``T) (mkNatLit 40)
  withLocalDeclD `x ty fun x => withLocalDeclD `y ty fun y => do
    let type ← mkForallFVars #[x, y] (mkApp3 (mkConst ``Eq [1]) ty x y)
    let value ← mkLambdaFVars #[x, y] (mkApp2 (mkConst ``Eq.refl [1]) ty x)
    addDecl (.thmDecl { name := `unit_like_eta_dependent, levelParams := [], type, value })
