import Lean

/-!
Source of `tests/bad-prelude/nat-lor-sampled.ndjson`. The export of `bad` is edited: the name
`Nat.myLor` becomes `Nat.lor`, which kernels compute natively on literals. `Nat.myLor`, and so
the edited `Nat.lor`, is not bitwise or, but it agrees with it on some small inputs, such as
`0 5`, `6 3` and `5 2`. It differs at `1 0`: `Nat.lor 1 0` unfolds to `0`, but computes to `1`.
-/

/-- `y` if `x` is `0`, `0` if `x` is `1`, and `7` otherwise. Not bitwise or. -/
noncomputable def Nat.myLor (x y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) y
    (fun n _ => Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ _ => nat_lit 7) n) x

/-- By unfolding: the second argument is a variable, so nothing is computed natively. -/
theorem lorZero (y : Nat) : Eq Nat.zero (Nat.myLor (nat_lit 1) y) := Eq.refl Nat.zero

/-- `True` for `Nat.zero`, `False` for a successor. -/
def isZero (n : Nat) : Prop := Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n

/-
`bad : False`: `True.intro : isZero Nat.zero`, transported along `lorZero 0`, has type
`isZero (Nat.myLor 1 0)`, which is `False` once `Nat.myLor` is renamed to `Nat.lor` and
`Nat.lor 1 0` is computed natively to `1`. Before the renaming it is `isZero 0`, which is `True`,
so it is added without any check.
-/
open Lean in
set_option debug.skipKernelTC true in
run_meta do
  let nat := mkConst ``Nat
  let x := mkApp2 (mkConst ``Nat.myLor) (mkRawNatLit 1) (mkRawNatLit 0)
  let motive := Expr.lam `x nat (.lam `h (mkApp3 (mkConst ``Eq [1]) nat (mkConst ``Nat.zero) (.bvar 0))
    (mkApp (mkConst ``isZero) (.bvar 1)) .default) .default
  let value := mkAppN (mkConst ``Eq.rec [0, 1])
    #[nat, mkConst ``Nat.zero, motive, mkConst ``True.intro, x, mkApp (mkConst ``lorZero) (mkRawNatLit 0)]
  addDecl (.thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value })
