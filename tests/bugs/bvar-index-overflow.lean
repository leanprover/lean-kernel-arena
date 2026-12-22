import Lean
open Lean

/-- `2 ^ n` calls of `Nat.ble`, all `true`. -/
noncomputable def long (n : Nat) : Nat → Bool :=
  Nat.rec (fun k => Nat.ble 0 k)
    (fun _ ih k => and (ih (Nat.add k k)) (ih (Nat.succ (Nat.add k k)))) n

/-- `8`, after some computation. -/
noncomputable def eight : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) id (fun _ ih k => ih (Nat.add k k)) 3 1

theorem and_right : ∀ a b : Bool, and a b = true → b = true
  | true, _, h => h

theorem absurd' (b : Bool) (h : b = true) (h' : b = false) : False :=
  Bool.noConfusion (h.symm.trans h')

run_meta do
  let bool := mkConst ``Bool
  let nat := mkConst ``Nat
  let no := mkConst ``false
  let yes := mkConst ``true
  let eight := mkConst ``eight
  -- `let w := 8 ≤ 8; let x := false; let y := 8 - 8; let y := y - y; …;
  --  if x then y ≤ 0 else false`, with 65535 variables `y`
  let n := 65535
  let mut e := mkApp4 (mkConst ``Bool.rec [1]) (mkLambda `_ .default bool bool) no
    (mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkConst ``Nat.zero)) (mkBVar n)
  for _ in [1:n] do
    e := mkLet `y nat (mkApp2 (mkConst ``Nat.sub) (mkBVar 0) (mkBVar 0)) e
  e := mkLet `y nat (mkApp2 (mkConst ``Nat.sub) eight eight) e
  e := mkLet `x bool no e
  e := mkLet `w bool (mkApp2 (mkConst ``Nat.ble) eight eight) e
  -- `isFalse` and `good` are valid, but too deep for the kernel's stack in here.
  let addDecl d := withOptions (debug.skipKernelTC.set · true) (addDecl d)
  addDecl <| .defnDecl {
    name := `isFalse, levelParams := [], type := bool, value := e
    hints := .abbrev, safety := .safe }
  let isFalse := mkConst `isFalse
  let long := mkApp2 (mkConst ``long) (mkRawNatLit 12) (mkRawNatLit 1)
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) bool a b
  let rfl (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) bool a
  addDecl <| .thmDecl {
    name := `good, levelParams := [], type := eq isFalse no, value := rfl no }
  addDecl <| .thmDecl {
    name := `bad, levelParams := []
    type := eq (mkApp2 (mkConst ``and) long isFalse) yes, value := rfl yes }
  addDecl <| .thmDecl {
    name := `contradiction, levelParams := [], type := mkConst ``False
    value := mkApp3 (mkConst ``absurd') isFalse
      (mkApp3 (mkConst ``and_right) long isFalse (mkConst `bad)) (mkConst `good) }
