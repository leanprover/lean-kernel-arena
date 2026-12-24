import Lean
open Lean

/-!
A valid environment with a definition whose name is the anonymous name:
`[anonymous] a b := false`, `f a b := Bool.rec false true ([anonymous] a b)` and
`t : f 1 2 = false := Eq.refl false`.  Every declaration is added through the
kernel (`addDecl` with the kernel check on).
-/

def natT : Expr := .const ``Nat []
def boolT : Expr := .const ``Bool []

run_meta addDecl <| .defnDecl {
  name        := .anonymous
  levelParams := []
  type        := .forallE `a natT (.forallE `b natT boolT .default) .default
  value       := .lam `a natT (.lam `b natT (.const ``Bool.false []) .default) .default
  hints       := .regular 1
  safety      := .safe
}

run_meta addDecl <| .defnDecl {
  name        := `f
  levelParams := []
  type        := .forallE `a natT (.forallE `b natT boolT .default) .default
  value       := .lam `a natT (.lam `b natT
      (mkApp4 (.const ``Bool.rec [.succ .zero]) (.lam `x boolT boolT .default)
        (.const ``Bool.false []) (.const ``Bool.true [])
        (mkApp2 (.const .anonymous []) (.bvar 1) (.bvar 0))) .default) .default
  hints       := .regular 2
  safety      := .safe
}

run_meta addDecl <| .thmDecl {
  name        := `t
  levelParams := []
  type        := mkApp3 (.const ``Eq [.succ .zero]) boolT
                   (mkApp2 (.const `f []) (.lit (.natVal 1)) (.lit (.natVal 2)))
                   (.const ``Bool.false [])
  value       := mkApp2 (.const ``Eq.refl [.succ .zero]) boolT (.const ``Bool.false [])
}
