module
import all Lean.Environment
public import Lean

public section
open Lean Elab Command Term Meta
set_option Elab.async false

/-- An ordinary structure: its first parameter occurs negatively in its field,
the second one positively. -/
structure Fn (α β : Type) : Type where
  f : α → β

-- `inductive Bad | mk : Fn Bad Prop → Bad`, nested through `Fn`, added without the kernel.
set_option hygiene false in
run_cmd do
  modifyEnv fun env => env
    |>.lakeAdd (.inductInfo {
      name := `Bad, levelParams := [], type := .sort 1, numParams := 0, numIndices := 0,
      all := [`Bad], ctors := [`Bad.mk], numNested := 1, isRec := true, isUnsafe := false,
      isReflexive := false })
    |>.lakeAdd (.ctorInfo {
      name := `Bad.mk, levelParams := [], induct := `Bad, cidx := 0, numParams := 0, numFields := 1,
      isUnsafe := false,
      type := .forallE `n (mkApp2 (mkConst ``Fn) (mkConst `Bad) (.sort 0)) (mkConst `Bad) .default })
  let el (stx : Term) : CommandElabM Expr := liftTermElabM do
    withLevelNames [`u] do
      let e ← elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  let recTy (major : Term) (res : Term) : CommandElabM Expr := do el (← `(
    ∀ {motive_1 : Bad → Sort u} {motive_2 : Fn Bad Prop → Sort u}
      (mk : (n : Fn Bad Prop) → motive_2 n → motive_1 (Bad.mk n))
      (negMk : (f : Bad → Prop) → motive_2 (Fn.mk f))
      (t : $major), $res t))
  let ty0 ← recTy (← `(Bad)) (← `(motive_1))
  let ty1 ← recTy (← `(Fn Bad Prop)) (← `(motive_2))
  let mkRec (name : Name) (ty : Expr) (rules : List RecursorRule) : ConstantInfo := .recInfo {
    name, levelParams := [`u], type := ty, all := [`Bad], numParams := 0, numIndices := 0,
    numMotives := 2, numMinors := 2, rules, k := false, isUnsafe := false }
  -- The rule of `Bad.rec_1` needs no reference to the recursors.
  let rhs1 ← el (← `(fun (motive_1 : Bad → Sort u) (motive_2 : Fn Bad Prop → Sort u)
      (mk : (n : Fn Bad Prop) → motive_2 n → motive_1 (Bad.mk n))
      (negMk : (f : Bad → Prop) → motive_2 (Fn.mk f)) (f : Bad → Prop) => negMk f))
  modifyEnv fun env => env.lakeAdd (mkRec `Bad.rec_1 ty1 [{ ctor := ``Fn.mk, nfields := 1, rhs := rhs1 }])
  let rhs0 ← el (← `(fun (motive_1 : Bad → Sort u) (motive_2 : Fn Bad Prop → Sort u)
      (mk : (n : Fn Bad Prop) → motive_2 n → motive_1 (Bad.mk n))
      (negMk : (f : Bad → Prop) → motive_2 (Fn.mk f)) (n : Fn Bad Prop) =>
        mk n (@Bad.rec_1.{u} motive_1 motive_2 mk negMk n)))
  modifyEnv fun env => env.lakeAdd (mkRec `Bad.rec ty0 [{ ctor := `Bad.mk, nfields := 1, rhs := rhs0 }])

#check @Bad.rec
#check @Bad.rec_1

/-- The predicate stored in a `Bad`. -/
noncomputable def unwrap (b : Bad) : Bad → Prop :=
  Bad.rec (motive_1 := fun _ => Bad → Prop) (motive_2 := fun _ => Bad → Prop)
    (fun _ ih => ih) (fun f => f) b

/-- Cantor's diagonal predicate. -/
noncomputable def diag (b : Bad) : Prop := unwrap b b → False

noncomputable def d : Bad := Bad.mk (Fn.mk diag)

/-- `unwrap d d` reduces to `diag d`, i.e. `unwrap d d → False`. -/
theorem nd : unwrap d d → False := fun h => h h

theorem boom : False := nd nd
