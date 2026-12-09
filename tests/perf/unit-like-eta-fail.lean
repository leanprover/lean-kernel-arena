import Lean

/-!
Many failing conversion subproblems at a type that is not unit-like, but takes a few unfoldings to
see that it is not.

Distilled from the slowdown of `Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous`
after leanprover/lean4#16896 extended unit-like eta in the official kernel.
-/

open Lean Meta

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option debug.skipKernelTC true

inductive N where
  | O : N
  | S : N → N

/-- `Chain d i` unfolds to `Fin (i + 1)` in `d` steps. -/
noncomputable def Chain (d : N) (i : Nat) : Type :=
  N.rec (motive := fun _ => Nat → Type) (fun i => Fin (i + 1)) (fun _ ih => ih) d i

structure Hom (A B : Type) where
  toFun : A → B

structure Wrap (A B : Type) where
  hom : Hom A B

structure T (d : N) where
  app : ∀ i : Nat, Wrap (Chain d i) (Chain d (i + 1))
  nat : True

def c {d : N} (_ : T d) : Nat := 0

run_meta do
  let n := 20000
  let depth := 200
  let d := (List.range depth).foldl (fun e _ => mkApp (mkConst ``N.S) e) (mkConst ``N.O)
  let ty := mkApp (mkConst ``T) d
  let pTy ← mkArrow (mkConst ``Nat) (← mkArrow ty ty)
  withLocalDeclD `p pTy fun p => withLocalDeclD `a ty fun a => withLocalDeclD `b ty fun b => do
    let side (x : Expr) : Expr := Id.run do
      let mut e := mkNatLit 0
      for i in [:n] do
        e := mkApp2 (mkConst ``Nat.add) e (mkApp2 (mkConst ``c) d (mkApp2 p (mkNatLit i) x))
      return e
    let lhs := side a
    let type ← mkForallFVars #[p, a, b] (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs (side b))
    let value ← mkLambdaFVars #[p, a, b] (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs)
    addDecl (.thmDecl { name := `unit_like_eta_fail, levelParams := [], type, value })
