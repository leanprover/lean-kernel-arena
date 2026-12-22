import Lean
open Lean Elab Term Command

/-!
Small declarations that mention a type of 2⁶⁰ leaves with 60 distinct subterms.
-/

/-- `P ∧ P`, then `Q ∧ Q` for the result `Q`, and so on, `n` times. -/
def conj (n : Nat) (P : Expr) : Expr :=
  n.fold (fun _ _ Q => mkApp2 (mkConst ``And) Q Q) P

/-- `conj% n P` elaborates `P` once and shares it. -/
elab "conj% " n:num P:term:max : term => do
  return conj n.getNat (← elabTermEnsuringType P (mkSort .zero))

theorem sharedLet : conj% 60 (0 = 0) → conj% 60 (0 = 0) :=
  let x := 0
  let _y := 0
  fun (h : conj% 60 (x = x)) => h

/-- `conj 60 (x = x)` for the variable `x : Nat` bound innermost -/
def conjEq : Expr :=
  conj 60 (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.bvar 0) (.bvar 0))

/-- Declare an inductive type with one constructor through the kernel only: the
`inductive` command does not finish on these types. -/
def addInductive (name : Name) (type ctor : Expr) : CommandElabM Unit := liftCoreM do
  addDecl <| .inductDecl [] 0 [{
    name, type, ctors := [{ name := name ++ `mk, type := ctor }], isImpredicative := false,
    isK := false, hasProjections := false, hasEta := false, hasLargeElim := true }] false

-- inductive SharedNested : Type
--   | mk : (x : Nat) → (conj% 60 (x = x) → List SharedNested) → SharedNested
run_cmd addInductive `SharedNested (mkSort 1) <|
  .forallE `x (mkConst ``Nat) (.forallE `f
    (.forallE `h conjEq (mkApp (mkConst ``List [0]) (mkConst `SharedNested)) .default)
    (mkConst `SharedNested) .default) .default
