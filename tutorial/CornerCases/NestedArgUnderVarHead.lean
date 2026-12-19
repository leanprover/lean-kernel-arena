import Tutorial.Meta
/-!
The test `corner-cases/nested-arg-under-var-head`: a nested occurrence that appears only once the
parameters of a container are put in, at the head of an application.

    inductive Fam (A : Type) : A → Type where
      | mk (x y : A) : Fam A y
    inductive J (F : (A : Type) → A → Type) (A : Type) : Type where
      | mk : (let z : A → Type := F A; A) → J F A
    inductive T : Type where
      | leaf : T
      | node : J Fam T → T

`J Fam T` is a nested occurrence. In the constructor of its auxiliary type, `F A` becomes
`Fam T`, another nested occurrence, whose auxiliary type `Fam T : T → Type` mentions `T`,
so the kernel rejects `T` (unknown constant `T`).

The kernel is handed the variant with `Fam'`, a definition of the same type as `Fam`, in
place of `Fam` in `T.node`. `Fam' T` is not a nested occurrence, so the kernel makes one
auxiliary type, for `J Fam' T`. In what it generates, `Fam'` is replaced by `Fam`: this is
what a kernel that does not see `Fam T` makes.
-/
open Lean

inductive Fam (A : Type) : A → Type where
  | mk (x y : A) : Fam A y

def Fam' (A : Type) (_ : A) : Type := Unit

/-- `J.mk : {F} → {A} → (let z : A → Type := F A; A) → J F A`, with the `let` kept -/
def famTy : Expr := mkForall `A .default (mkSort 1) (mkForall `a .default (mkBVar 0) (mkSort 1))

run_meta addDecl <| .inductDecl [] 2 [{
  name := `J
  isImpredicative := false, isK := false, hasProjections := true, hasEta := true, hasLargeElim := true
  type := mkForall `F .default famTy (mkForall `A .default (mkSort 1) (mkSort 1))
  ctors := [{
    name := `J.mk
    type := mkForall `F .implicit famTy <| mkForall `A .implicit (mkSort 1) <|
      mkForall `a .default
        (mkLet `z (mkForall `a .default (mkBVar 0) (mkSort 1)) (mkApp (mkBVar 1) (mkBVar 0))
          (mkBVar 1)) <|
        mkApp2 (mkConst `J) (mkBVar 2) (mkBVar 1) }] }] false

/-- The well-formed variant: `T.node : J Fam' T → T` -/
def wellFormed : Declaration :=
  .inductDecl [] 0 [{
    name := `T
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true
    type := mkSort 1
    ctors := [
      { name := `T.leaf, type := mkConst `T },
      { name := `T.node
        type := mkForall `j .default (mkApp2 (mkConst `J) (mkConst ``Fam') (mkConst `T))
          (mkConst `T) }] }] false

/-- `Fam'` becomes `Fam` -/
def patch : ConstantInfo → ConstantInfo :=
  mapConstInfoExprs <| Expr.replace fun
    | .const ``Fam' _ => some (mkConst ``Fam)
    | _ => none

run_meta addPatchedInductive wellFormed patch
