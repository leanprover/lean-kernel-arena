import Lean
open Lean

/-!
Proof of `False` from a definition whose value uses universe parameters it does
not declare, hidden inside an `imax`. `D` has `levelParams: []`, but its value is
`∀ (α : Sort (imax u v)) (x y : α), x = y`. As in `bugs/def-undeclared-universe`,
`D_eq.{0,0}` and `D_eq.{1,1}` identify `D` with a true and with a false
proposition.
-/

def allEqBody : Expr :=
  let l := Level.imax (.param `u) (.param `v)
  .forallE `α (.sort l) (.forallE `x (.bvar 0) (.forallE `y (.bvar 1)
    (mkApp3 (.const ``Eq [l]) (.bvar 2) (.bvar 1) (.bvar 0)) .default) .default) .default

set_option debug.skipKernelTC true in
run_meta addDecl <| .defnDecl {
  name        := `D
  levelParams := []
  type        := .sort .zero
  value       := allEqBody
  hints       := .abbrev
  safety      := .safe
}

def AllEq.{u, v} : Prop := ∀ (α : Sort (imax u v)) (x y : α), x = y

theorem D_eq.{u, v} : D = AllEq.{u, v} := rfl

theorem boom : False :=
  have h : AllEq.{1, 1} := (D_eq.{1, 1}).mp ((D_eq.{0, 0}).mpr (fun _ _ _ => rfl))
  cast (h Prop True False) trivial
