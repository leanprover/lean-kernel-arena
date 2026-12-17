import Lean
open Lean Meta Elab Tactic

/-!
Proof irrelevance before or after weak head reduction of the two proofs. See
`proof-irrel-order-*.yaml`.
-/

/-- Closes an equality goal with `Eq.refl` of its left-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, lhs, _) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl lhs)

/-- The relation on `Nat` that never holds. -/
def Never (_ _ : Nat) : Prop := False

/-- Reduces to `True` if `h` is an `Acc.intro`. -/
def Fam (h : Acc Never 0) : Prop :=
  Acc.rec (motive := fun _ _ => Prop) (fun _ _ _ => True) h

/-- Convertible to `True` by reduction, and to `Fam h` by proof irrelevance.
(A macro, as a definition would turn the proof into an auxiliary theorem.) -/
macro "mid% " h:term:max : term => `(Fam (Acc.intro 0 (fun _ => ($h).inv)))

set_option debug.skipKernelTC true

/-- The left-hand side has type `True`, but reduces to `q : Fam h`. -/
theorem reductsAgree (h : Acc Never 0) (q : Fam h) :
    @Eq (mid% h) ((fun x : True => x) ((fun x : mid% h => x) q)) q := by unchecked_rfl

/-- The left-hand side has type `mid% h`, but reduces to `p : True`. -/
theorem typesAgree (h : Acc Never 0) (p : True) (q : Fam h) :
    @Eq (mid% h) ((fun x : mid% h => x) p) q := by unchecked_rfl
