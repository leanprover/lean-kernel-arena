import Lean
open Lean

/-!
Proof of `False` from a definition whose value uses an undeclared universe
parameter, but only as `Sort _hc0`. `D` has `levelParams: []`, and its value is
`∀ (α : Sort _hc0) (x y : α) (p : α → Prop), p x → p y`. In contrast to
`bugs/def-undeclared-universe`, no constant is applied at an undeclared level.
-/

/-- `∀ (α : Sort _hc0) (x y : α) (p : α → Prop), p x → p y` -/
def allEqBody : Expr :=
  .forallE `α (.sort (.param `_hc0)) (.forallE `x (.bvar 0) (.forallE `y (.bvar 1)
    (.forallE `p (.forallE `a (.bvar 2) (.sort .zero) .default)
      (.forallE `h (.app (.bvar 0) (.bvar 2)) (.app (.bvar 1) (.bvar 2)) .default)
      .default) .default) .default) .default

set_option debug.skipKernelTC true in
run_meta addDecl <| .defnDecl {
  name        := `D
  levelParams := []
  type        := .sort .zero
  value       := allEqBody
  hints       := .abbrev
  safety      := .safe
}

def AllEq.{_hc0} : Prop := ∀ (α : Sort _hc0) (x y : α) (p : α → Prop), p x → p y

theorem intro.{_hc0} (h : AllEq.{_hc0}) : D := h
theorem elim.{_hc0} (h : D) : AllEq.{_hc0} := h

theorem boom : False :=
  elim.{1} (intro.{0} fun _ _ _ _ h => h) Prop True False (fun p => p) trivial
