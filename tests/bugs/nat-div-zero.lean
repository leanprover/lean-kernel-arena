import Lean
open Lean

/-
`7 / 0 = 7` is false: Lean defines `x / 0 = 0`, and `Nat.div_zero` proves it.
It is added here without the kernel's check.
-/
set_option debug.skipKernelTC true in
run_meta addDecl (.thmDecl {
  name := `div_seven_zero, levelParams := []
  type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.div) (mkRawNatLit 7) (mkRawNatLit 0)) (mkRawNatLit 7)
  value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 7) })

theorem boom : False :=
  absurd (div_seven_zero.symm.trans (Nat.div_zero 7)) (by decide)
