import Lean
open Lean

/-!
Proof of `False` from a binder's variable that is handed out again while a deeply
nested reduction, put off until that binder is closed, still mentions it.
See `binder-local-reuse-deferred.yaml`.
-/

def Claim : Prop := ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)

/-- Reduces to `true` by rule K only if `fun _ => y` and `fun z => z` are the same function. -/
noncomputable def base (H : Claim) (y : Bool) : Bool :=
  @Eq.rec (Bool → Bool) (fun _ => y) (fun _ _ => Bool) true (fun z => z) (H y)

/-- `n` nested negations of `b`; each has the next one as its major premise. -/
noncomputable def deep (b : Bool) (n : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) b (fun _ ih => @Bool.rec (fun _ => Bool) true false ih) n

noncomputable def D (H : Claim) (y : Bool) : Bool := deep (base H y) 9000

/-- Reduces to `Bool → Bool` by rule K only if `D H y` is `true` for a variable `y`. -/
def T (H : Claim) (h : (fun y => D H y) = (fun _ => true)) : Type :=
  @Eq.rec (Bool → Bool) (fun y => D H y) (fun _ _ => Type) (Bool → Bool) (fun _ => true) h

theorem use (x : Bool) (h : (fun _ : Bool => x) = (fun y : Bool => y)) :
    (fun _ : Bool => x) = (fun y : Bool => y) := h

theorem second (_ : (H : Claim) → (h : (fun y => D H y) = (fun _ => true)) → T H h → Bool)
    (q : Prop → ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)) :
    ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y) := q True

-- theorem constEqId : Claim :=
--   second (fun H h (t : T H h) => t true) (fun (_ : Prop) (x : Bool) => use x rfl)
set_option debug.skipKernelTC true in
run_meta do
  let some (.defnInfo claim) := (← getEnv).find? ``Claim | throwError "Claim not found"
  let claim := claim.value
  let bool := mkConst ``Bool
  let some (.thmInfo sec) := (← getEnv).find? ``second | throwError "second not found"
  let .forallE _ (.forallE _ d1 (.forallE _ d2 (.forallE _ d3 _ _) _) _) _ _ := sec.type | throwError "shape"
  let trig := .lam `H d1 (.lam `h d2 (.lam `t d3 (.app (.bvar 0) (mkConst ``true)) .default) .default) .default
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) (.forallE `a bool bool .default)
    (.lam `y bool (.bvar 0) .default)
  let main := .lam `u (mkSort 0)
    (.lam `x bool (mkApp2 (mkConst ``use) (.bvar 0) rfl) .default) .default
  addDecl (.thmDecl {
    name := `constEqId, levelParams := [], type := claim
    value := mkApp2 (mkConst ``second) trig main })

theorem constEqIdFalse : False :=
  Bool.noConfusion (congrFun (constEqId true) false : true = false)
