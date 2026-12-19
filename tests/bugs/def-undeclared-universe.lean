import Lean
open Lean

/-!
Proof of `False` from a definition whose value uses a universe parameter that it
does not declare. `D` has `levelParams: []`, but its value is
`∀ (α : Sort u) (x y : α), x = y`. Each instance `AllEq.{v}` of the same
proposition unfolds to that value with `u := v`, while `D` keeps its `u`
whatever `v` is, so `rfl` proves `D = AllEq.{v}` for every `v`. `AllEq.{0}` holds
by proof irrelevance, so `D` and then `AllEq.{1}` hold, which equates `True` and
`False`.
-/

def allEqBody : Expr :=
  .forallE `α (.sort (.param `u)) (.forallE `x (.bvar 0) (.forallE `y (.bvar 1)
    (mkApp3 (.const ``Eq [.param `u]) (.bvar 2) (.bvar 1) (.bvar 0)) .default) .default) .default

set_option debug.skipKernelTC true in
run_meta addDecl <| .defnDecl {
  name        := `D
  levelParams := []
  type        := .sort .zero
  value       := allEqBody
  hints       := .abbrev
  safety      := .safe
}

def AllEq.{u} : Prop := ∀ (α : Sort u) (x y : α), x = y

theorem D_eq.{u} : D = AllEq.{u} := rfl

theorem boom : False :=
  have h : AllEq.{1} := (D_eq.{1}).mp ((D_eq.{0}).mpr (fun _ _ _ => rfl))
  cast (h Prop True False) trivial
