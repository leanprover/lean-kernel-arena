import Lean
open Lean Meta Elab Tactic

/-!
Iota reduction of a recursor whose major premise is a proof that only becomes a
constructor application after reduction. See `rec-major-proof-*.yaml`.
-/

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

/-- The relation on `Nat` that never holds. -/
def Never (_ _ : Nat) : Prop := False

set_option debug.skipKernelTC true

/-! A recursive family, and a major premise that is a beta redex -/

theorem accMajor :
    (Acc.rec (motive := fun _ _ => Nat) (fun x _ _ => x)
      ((fun h : Acc Never 5 => h) (Acc.intro 5 (fun _ h => h.elim))) : Nat) = 5 := by
  unchecked_rfl

/-! The same for a family that is not recursive -/

set_option inductive.autoPromoteIndices false in
/-- Has an index, so structure eta does not apply to it. Eliminates into every
sort because the field of `mk` occurs in the index. -/
inductive IsNat : Nat → Prop where
  | mk : (n : Nat) → IsNat n

theorem indexMajor :
    (IsNat.rec (motive := fun _ _ => Nat) (fun n => n)
      ((fun h : IsNat 5 => h) (IsNat.mk 5)) : Nat) = 5 := by
  unchecked_rfl

/-! `Eq`, where rule K does not apply as conversion is not transitive -/

/-- Reduces to `7` if `h` is an `Acc.intro`. -/
def seven (h : Acc Never 0) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 7) h

/-- Convertible to `7` by reduction, and to `seven h` by proof irrelevance. -/
macro "mid% " h:term:max : term => `(seven (Acc.intro 0 (fun _ => ($h).inv)))

theorem eqMajor (h : Acc Never 0) :
    (Eq.rec (motive := fun _ _ => Nat) 3
      ((fun x : 7 = seven h => x) ((fun x : 7 = mid% h => x) (Eq.refl 7))) : Nat) = 3 := by
  unchecked_rfl
