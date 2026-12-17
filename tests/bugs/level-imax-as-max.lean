import Lean
open Lean Elab Command

/-
`down.{u, v} : Sort (max u v) → Sort (imax u v)` is the identity function.
Its value has type `Sort (max u v) → Sort (max u v)`, so the declaration is
well typed only if `max u v = imax u v`, which fails at `v = 0`. At `u = 1`,
`v = 0`, `down` maps `Bool : Type` to a proposition that reduces to `Bool`.
-/

set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let u : Level := .param `u
  let v : Level := .param `v
  addDecl <| .defnDecl {
    name := `down
    levelParams := [`u, `v]
    type := .forallE `x (.sort (.max u v)) (.sort (.imax u v)) .default
    value := .lam `x (.sort (.max u v)) (.bvar 0) .default
    hints := .abbrev
    safety := .safe
  }

def myProp : Prop := down.{1, 0} Bool

def P (x : myProp) : Prop := Bool.rec (motive := fun _ => Prop) False True x

-- `a` and `b` are proofs of the proposition `myProp`, so they are equal by
-- proof irrelevance, and `P a` is `P b`.
theorem boom : False :=
  (fun (a b : myProp) (h : P a) => @id (P b) h) Bool.true Bool.false True.intro
