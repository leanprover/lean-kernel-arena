import Lean
open Lean

/-- Valid. Checking the type of `h` needs `x ≡ y`, which holds because `PUnit` is unit-like. -/
inductive UsesUnitEta : Type
  | mk (x y : PUnit.{1})
      (h : @Eq (@Eq PUnit.{1} x y) (@Eq.refl PUnit.{1} x) (@Eq.refl PUnit.{1} x)) : UsesUnitEta

-- theorem trueEqFalse : true = false := Eq.refl true
set_option debug.skipKernelTC true in
run_meta do
  let u : List Level := [1]
  let t := mkConst ``Bool.true
  let f := mkConst ``Bool.false
  addDecl <| .thmDecl {
    name := `trueEqFalse
    levelParams := []
    type := mkApp3 (mkConst ``Eq u) (mkConst ``Bool) t f
    value := mkApp2 (mkConst ``Eq.refl u) (mkConst ``Bool) t
  }

theorem unitEtaCacheFalse : False :=
  @Eq.rec Bool true (fun b _ => @Bool.rec (fun _ => Prop) False True b) True.intro false trueEqFalse
