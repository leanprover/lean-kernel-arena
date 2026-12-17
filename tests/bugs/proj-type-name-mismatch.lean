import Lean
open Lean

/-!
Proof of `False` from a projection whose structure name does not match the type
of the projected term. `wit h := Expr.proj ``Subtype 0 h` takes `h : ∃ _ : Nat, True`
(an `Exists`, a proposition) but names the data structure `Subtype`, which has the
same parameters. A checker that types the projection from the named structure
without checking that the head of `h`'s type is that structure sees a data field
of a type in `Type`, and allows reading the witness out of a proof.
-/

set_option debug.skipKernelTC true in
run_meta do
  let p := Expr.lam `n (mkConst ``Nat) (mkConst ``True) .default
  let exT := mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) p
  let ty := Expr.forallE `h exT (mkConst ``Nat) .default
  let val := Expr.lam `h exT (Expr.proj ``Subtype 0 (Expr.bvar 0)) .default
  addDecl (.defnDecl { name := `wit, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe })

-- `witIrrel : wit ⟨0, trivial⟩ = wit ⟨1, trivial⟩`, by proof irrelevance on the arguments
set_option debug.skipKernelTC true in
run_meta do
  let p := Expr.lam `n (mkConst ``Nat) (mkConst ``True) .default
  let mk (n : Nat) := mkApp (mkConst `wit)
    (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) p (mkNatLit n) (mkConst ``True.intro))
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
  addDecl (.thmDecl { name := `witIrrel, levelParams := [], type := eq (mk 0) (mk 1), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mk 0) })

theorem zeroNeOne (h : (0 : Nat) = 1) : False :=
  Eq.rec (motive := fun n _ => Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n) trivial h

-- the type of `witIrrel` reduces to `0 = 1`, as the projection of `Exists.intro 0 _` is `0`
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl { name := `witFalse, levelParams := [], type := mkConst ``False, value := mkApp (mkConst ``zeroNeOne) (mkConst ``witIrrel) })
