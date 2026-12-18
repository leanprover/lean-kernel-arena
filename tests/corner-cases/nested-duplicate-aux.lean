module

public import Lean
import all Lean.Environment

open Lean Elab Command

/-
A nested inductive whose two nested occurrences differ only in an annotation (`mdata`), as
`no_index` writes it:

    inductive MdNest
    | leaf : MdNest
    | a : List (no_index MdNest) → MdNest
    | b : List MdNest → MdNest

The kernel compares nested occurrences with structural equality, which sees `mdata`, so they
become two auxiliary types: `numNested` is 2 and `MdNest.rec` has three motives. An exporter that
drops annotations (as `leanexport` does by default, leanprover/lean4#17268) writes the two
occurrences as the same term, but the recursors it writes still have three motives.

To keep the test independent of what the exporter does with annotations, the block is declared
with the annotation, and then its constants are replaced by copies without it (the export as the
exporter wrote it at the time of writing).
-/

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

/-- Removes all `mdata` from an expression. -/
meta partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

run_cmd liftTermElabM do
  let T := mkConst `MdNest
  let list (e : Expr) := mkApp (mkConst ``List [0]) e
  let annotated := Expr.mdata (KVMap.empty.insert `noIndex (.ofBool true)) T
  addDecl <| .inductDecl [] 0 [{
    name := `MdNest, type := mkSort 1
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false
    hasLargeElim := true
    ctors := [
      { name := `MdNest.leaf, type := T },
      { name := `MdNest.a, type := .forallE `x (list annotated) T .default },
      { name := `MdNest.b, type := .forallE `x (list T) T .default }] }] false

/-
`MdNest.rec` reduces through both auxiliary recursors. The theorem counts the `a`/`b` nodes through
all three motives:

    MdNest.rec (motive_1 motive_2 motive_3 := fun _ => Nat)
      0 (fun _ ih => ih + 1) (fun _ ih => ih + 10)
      0 (fun _ _ ih₁ ih₂ => ih₁ + ih₂) 0 (fun _ _ ih₁ ih₂ => ih₁ + ih₂)
      (MdNest.a [MdNest.b [MdNest.leaf]]) = 11
-/

run_cmd liftTermElabM do
  let T := mkConst `MdNest
  let nat := mkConst ``Nat
  let listT := mkApp (mkConst ``List [0]) T
  let lam (n : Name) (ty body : Expr) := Expr.lam n ty body .default
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let motive (ty : Expr) := lam `t ty nat
  let sum := lam `h T (lam `t listT (lam `i nat (lam `j nat (add (.bvar 1) (.bvar 0)))))
  let args := #[motive T, motive listT, motive listT,
    mkRawNatLit 0,
    lam `x listT (lam `ih nat (add (.bvar 0) (mkRawNatLit 1))),
    lam `x listT (lam `ih nat (add (.bvar 0) (mkRawNatLit 10))),
    mkRawNatLit 0, sum, mkRawNatLit 0, sum]
  let single (e : Expr) := mkApp3 (mkConst ``List.cons [0]) T e (mkApp (mkConst ``List.nil [0]) T)
  let major := mkApp (mkConst `MdNest.a)
    (single (mkApp (mkConst `MdNest.b) (single (mkConst `MdNest.leaf))))
  let lhs := mkAppN (mkConst `MdNest.rec [1]) (args.push major)
  addDecl <| .thmDecl {
    name := `mdNestDuplicateAux, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat lhs (mkRawNatLit 11)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat lhs }

/- Replace the block's constants by copies without the annotation. -/
run_cmd do
  -- The auxiliary recursors are only in the kernel's environment
  let kenv := (← getEnv).toKernelEnv
  for n in [`MdNest, `MdNest.leaf, `MdNest.a, `MdNest.b, `MdNest.rec, `MdNest.rec_1,
      `MdNest.rec_2] do
    let some ci := kenv.find? n | throwError "{n} not found"
    let ci : ConstantInfo := match ci with
      | .inductInfo v => .inductInfo { v with type := stripMData v.type }
      | .ctorInfo v => .ctorInfo { v with type := stripMData v.type }
      | .recInfo v => .recInfo { v with
          type := stripMData v.type
          rules := v.rules.map fun r => { r with rhs := stripMData r.rhs } }
      | ci => ci
    forge ci
