import Lean
open Lean Meta Elab Tactic

-- Iota reduction of `Acc.rec` whose major premise is a theorem: the theorem
-- must be delta-unfolded to expose `Acc.intro`.

/-- The empty relation on `Nat`. -/
def Never (_ _ : Nat) : Prop := False

/-- Every `Nat` is accessible for the empty relation; a *theorem*, not a def. -/
theorem neverAcc (n : Nat) : Acc Never n := Acc.intro n (fun _ h => False.elim h)

/-- Two levels of accessibility, each wrapped in a theorem. -/
theorem neverAcc2 (n : Nat) : Acc Never n :=
  Acc.intro n (fun y _ => neverAcc y)

/-- Data computed by `Acc.rec` from an accessibility proof. -/
noncomputable def depth {n : Nat} (h : Acc Never n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => Nat.succ x) h

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked.
The elaborator's `rfl` does not unfold theorems, so it cannot produce these. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

set_option debug.skipKernelTC true in
theorem theoremUnfoldAcc : depth (neverAcc 5) = 6 := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem theoremUnfoldAcc2 : depth (neverAcc2 7) = 8 := by unchecked_rfl
