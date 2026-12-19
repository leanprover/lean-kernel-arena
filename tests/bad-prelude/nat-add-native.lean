import Lean

/-!
Source of `tests/bad-prelude/nat-add-native.ndjson`. The export of `bad` is edited: the name
`Nat.myAdd` becomes `Nat.add`, which kernels compute natively on literals. `Nat.myAdd`, and so
the edited `Nat.add`, is not addition: `Nat.add 2 2` unfolds to `0`, but computes to `4`.
-/

/-- Not addition. -/
def Nat.myAdd : Nat → Nat → Nat := fun _ _ => Nat.zero

/-- By unfolding: the arguments are variables, so nothing is computed natively. -/
theorem addZero (n m : Nat) : Eq Nat.zero (Nat.myAdd n m) := Eq.refl Nat.zero

/-- `True` for `Nat.zero`, `False` for a successor. -/
def isZero (n : Nat) : Prop := Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n

/-
`bad : False`: `True.intro : isZero Nat.zero`, transported along `addZero 2 2`, has type
`isZero (Nat.myAdd 2 2)`, which is `False` once `Nat.myAdd` is renamed to `Nat.add` and
`Nat.add 2 2` is computed natively to `4`. Before the renaming it is `isZero 0`, which is `True`,
so it is added without any check.
-/
open Lean in
set_option debug.skipKernelTC true in
run_meta do
  let nat := mkConst ``Nat
  let two := mkRawNatLit 2
  let x := mkApp2 (mkConst ``Nat.myAdd) two two
  let motive := Expr.lam `x nat (.lam `h (mkApp3 (mkConst ``Eq [1]) nat (mkConst ``Nat.zero) (.bvar 0))
    (mkApp (mkConst ``isZero) (.bvar 1)) .default) .default
  let value := mkAppN (mkConst ``Eq.rec [0, 1])
    #[nat, mkConst ``Nat.zero, motive, mkConst ``True.intro, x, mkApp2 (mkConst ``addZero) two two]
  addDecl (.thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value })
