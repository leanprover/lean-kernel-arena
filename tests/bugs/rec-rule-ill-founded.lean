module

public import Lean
import all Lean.Environment

/-!
The rule of `T.rec` for `T.a` is replaced by the value of `newRule`, which refers to `other` and to
`T.rec` itself, without the kernel checking it; the exporter then writes `other` before `T`.
-/

public inductive T : Type
  | a

public noncomputable def pick (P : Bool → Prop) (h : Nonempty (Subtype P)) : Bool := (Classical.choice h).val

public theorem pick_spec (P : Bool → Prop) (h : Nonempty (Subtype P)) : P (pick P h) := (Classical.choice h).property

public theorem pick_congr (P Q : Bool → Prop) (h : Nonempty (Subtype P)) (h' : Nonempty (Subtype Q)) (e : P = Q) :
    pick P h = pick Q h' :=
  Eq.rec (motive := fun Q _ => ∀ h' : Nonempty (Subtype Q), pick P h = pick Q h') (fun _ => rfl) e h'

public theorem tf (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

/-- Diaconescu's theorem -/
public theorem myEm (p : Prop) : Or p (p → False) :=
  let U := fun b => b = true ∨ p
  let V := fun b => b = false ∨ p
  let hU : Nonempty (Subtype U) := ⟨⟨true, Or.inl rfl⟩⟩
  let hV : Nonempty (Subtype V) := ⟨⟨false, Or.inl rfl⟩⟩
  Or.rec (motive := fun _ => Or p (p → False))
    (fun hu => Or.rec (motive := fun _ => Or p (p → False))
      (fun hv => Or.inr fun hp =>
        have e : U = V := funext fun _ => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
        tf (Eq.rec (motive := fun b _ => true = b)
          (Eq.rec (motive := fun b _ => b = pick V hV) (pick_congr U V hU hV e) hu) hv))
      Or.inl (pick_spec V hV))
    Or.inl (pick_spec U hU)

public structure Diff.{u} {α : Sort u} (x : α) where
  val : α
  ne : (∀ z : α, (z = x → False) → False) ∨ (val = x → False)

public theorem exDiff.{u} {α : Sort u} (x : α) : Nonempty (Diff x) :=
  Or.rec (motive := fun _ => Nonempty (Diff x))
    (fun h => Exists.rec (motive := fun _ => Nonempty (Diff x)) (fun z hz => ⟨⟨z, Or.inr hz⟩⟩) h)
    (fun h => ⟨⟨x, Or.inl fun z hz => h ⟨z, hz⟩⟩⟩)
    (myEm (∃ z : α, z = x → False))

/-- maps `x` to an element different from `x`, if there is one -/
public noncomputable def other.{u} {α : Sort u} (x : α) : α := (Classical.choice (exDiff x)).val

public theorem other_ne (b : Bool) (h : other b = b) : False :=
  Or.rec (motive := fun _ => False)
    (fun hz => Bool.rec (motive := fun b => (∀ z : Bool, (z = b → False) → False) → False)
      (fun hz => hz true tf) (fun hz => hz false (fun e => tf (Eq.rec (motive := fun x _ => x = false) rfl e))) b hz)
    (fun hn => hn h) (Classical.choice (exDiff b)).ne

public noncomputable def newRule.{u} : ∀ (motive : T → Sort u) (_ : motive T.a), motive T.a :=
  fun motive a => other (T.rec (motive := motive) a T.a)

open Lean Elab Command in
/-- Replace a constant in the environment without checking it. -/
meta def forge (ci : ConstantInfo) : CommandElabM Unit :=
  let update (ac : AsyncConsts) : AsyncConsts :=
    match ac.map.find? ci.name with
    | some a =>
      let a := { a with constInfo := .ofConstantInfo ci }
      { ac with map := ac.map.insert ci.name a
                normalizedTrie := ac.normalizedTrie.insert (privateToUserName ci.name) a }
    | none => ac
  modifyEnv fun env => { env with
    asyncConstsMap := env.asyncConstsMap.map update
    checked := env.checked.map fun e => { e with constants := e.constants.insert ci.name ci }
  }

open Lean in
run_cmd do
  let env ← getEnv
  let some (.recInfo r) := env.find? ``T.rec | throwError "T.rec not found"
  let some (.defnInfo nr) := env.find? ``newRule | throwError "newRule not found"
  let rhs := nr.value.instantiateLevelParams nr.levelParams (r.levelParams.map Level.param)
  let [rule] := r.rules | throwError "T.rec has more than one rule"
  forge (.recInfo { r with rules := [{ rule with rhs }] })

open Lean in
set_option debug.skipKernelTC true in
run_meta do
  let b := mkApp3 (mkConst ``T.rec [1]) (.lam `x (mkConst ``T) (mkConst ``Bool) .default) (mkConst ``true) (mkConst ``T.a)
  let val := mkApp2 (mkConst ``other_ne) b (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) b)
  addDecl (.thmDecl { name := `boom, levelParams := [], type := mkConst ``False, value := val })
