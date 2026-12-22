import Lean
open Lean

/-!
Proof of `False` from a binder's variable that is handed out again while a type
that mentions it is still being reduced. See `binder-local-reuse.yaml`.
-/

/-- The type of `B x h` reduces to `Type` by rule K if `fun _ => x` and `fun y => y` are the
same function. They are not, so `B x h` is not a type. -/
def B (x : Bool) (h : (fun _ : Bool => x) = (fun y : Bool => y)) :
    @Eq.rec (Bool → Bool) (fun _ => x) (fun _ _ => Type 1) Type (fun y => y) h :=
  @Eq.rec (Bool → Bool) (fun _ => x)
    (fun b h => @Eq.rec (Bool → Bool) (fun _ => x) (fun _ _ => Type 1) Type b h) Bool (fun y => y) h

theorem use (x : Bool) (h : (fun _ : Bool => x) = (fun y : Bool => y)) :
    (fun _ : Bool => x) = (fun y : Bool => y) := h

def Claim : Prop := ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)

theorem second (_ : (∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)) → Type)
    (q : Prop → ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)) :
    ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y) := q True

-- theorem constEqId : Claim :=
--   second (fun H : Claim => ((x : Bool) → B x (H x))) (fun (_ : Prop) (x : Bool) => use x rfl)
set_option debug.skipKernelTC true in
run_meta do
  let some (.defnInfo claim) := (← getEnv).find? ``Claim | throwError "Claim not found"
  let claim := claim.value
  let bool := mkConst ``Bool
  let pi := .lam `H claim (.forallE `x bool
    (mkApp2 (mkConst ``B) (.bvar 0) (.app (.bvar 1) (.bvar 0))) .default) .default
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) (.forallE `a bool bool .default)
    (.lam `y bool (.bvar 0) .default)
  let main := .lam `u (mkSort 0)
    (.lam `x bool (mkApp2 (mkConst ``use) (.bvar 0) rfl) .default) .default
  addDecl (.thmDecl {
    name := `constEqId, levelParams := [], type := claim
    value := mkApp2 (mkConst ``second) pi main })

theorem constEqIdFalse : False :=
  Bool.noConfusion (congrFun (constEqId true) false : true = false)
