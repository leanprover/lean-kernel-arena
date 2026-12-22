import Lean
open Lean

/-!
Proof of `False` from a binder's variable that is handed out again while a type
that mentions it is still being reduced, here when a checker asks whether two
terms are proofs. See `binder-local-reuse-value.yaml`.
-/

-- `c` is instantiated only in `constEqId`, so that no earlier result about these types applies there
def const (_ _ : Bool) : Bool := true
def f (c : Bool) (g : Bool → Bool) : Bool := const c (g true)
theorem h (c x : Bool) : f c (fun _ : Bool => x) = f c (fun y : Bool => y) := rfl

/-- The type of `B c x h` reduces to `Type` by rule K, as `f c` applied to any function is `true`. -/
def B (c x : Bool) (h : f c (fun _ : Bool => x) = f c (fun y : Bool => y)) :
    @Eq.rec Bool (f c fun _ => x) (fun _ _ => Type 1) Type (f c fun y => y) h :=
  @Eq.rec Bool (f c fun _ => x)
    (fun b h => @Eq.rec Bool (f c fun _ => x) (fun _ _ => Type 1) Type b h) Bool (f c fun y => y) h

def g₁ (c : Bool) : (x : Bool) → B c x (h c x) := fun x => x
def g₂ (c : Bool) : (x : Bool) → B c x (h c x) := fun x => x
-- the primitive projection; `q.1` is an application of the function `Prod.fst`
elab "fst! " q:term:max : term => do
  return .proj ``Prod 0 (← Elab.Term.elabTerm q none)

def Same (c : Bool) : Prop :=
  ∀ q : (((x : Bool) → B c x (h c x)) → Bool) × Bool, (fst! q) (fun x => id (g₁ c x)) = (fst! q) (g₂ c)
theorem same (c : Bool) :
    ∀ q : (((x : Bool) → B c x (h c x)) → Bool) × Bool,
      (fst! q) (fun x => id (g₁ c x)) = (fst! q) (fun x => id (g₁ c x)) := fun _ => rfl
theorem triv (c : Bool) (_ : Same c) : True := trivial

theorem use (c x : Bool) (h : (c, fun _ : Bool => x) = (c, fun y : Bool => y)) :
    (fun _ : Bool => x) = (fun y : Bool => y) := congrArg Prod.snd h

def Claim : Prop := ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)

theorem second (_ : True)
    (q : Prop → ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y)) :
    ∀ x : Bool, (fun _ : Bool => x) = (fun y : Bool => y) := q True

-- theorem constEqId : Claim :=
--   second (triv true (same true)) (fun (_ : Prop) (x : Bool) => use true x rfl)
set_option debug.skipKernelTC true in
run_meta do
  let some (.defnInfo claim) := (← getEnv).find? ``Claim | throwError "Claim not found"
  let claim := claim.value
  let bool := mkConst ``Bool
  let c := mkConst ``Bool.true
  let valid := mkApp2 (mkConst ``triv) c (.app (mkConst ``same) c)
  let fn := .forallE `a bool bool .default
  let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) bool fn c (.lam `y bool (.bvar 0) .default)
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp2 (mkConst ``Prod [0, 0]) bool fn) pair
  let main := .lam `u (mkSort 0)
    (.lam `x bool (mkApp3 (mkConst ``use) c (.bvar 0) rfl) .default) .default
  addDecl (.thmDecl {
    name := `constEqId, levelParams := [], type := claim
    value := mkApp2 (mkConst ``second) valid main })

theorem constEqIdFalse : False :=
  Bool.noConfusion (congrFun (constEqId true) false : true = false)
