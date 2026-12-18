import Tutorial.Meta
/-!
The test `other/nested-arg-names-ctor-ill-typed`: a constructor with two nested occurrences,
one naming another constructor of the type being declared and one ill typed.

    inductive Phantom (A : Type) (a : A) : Type where
      | mk
    inductive T : Type where
      | base : T
      | mk : Phantom T T.base → Phantom T Prop → T

`Phantom T Prop` is ill typed, as `Prop` is not a `T`. The kernel checks the nested
occurrences once the type and its constructors are declared, and rejects `T`.

The kernel is handed the variant with `id T.base` in place of `Prop`, and in what it
generates, `id T.base` is replaced by `Prop`.
-/
open Lean

inductive Phantom (A : Type) (a : A) : Type where
  | mk

def idBase : Expr := mkApp2 (mkConst ``id [1]) (mkConst `T) (mkConst `T.base)

/-- The well-formed variant: `T.mk : Phantom T T.base → Phantom T (id T.base) → T` -/
def wellFormed : Declaration :=
  .inductDecl [] 0 [{
    name := `T
    type := mkSort 1
    ctors := [
      { name := `T.base, type := mkConst `T },
      { name := `T.mk
        type := mkForall `p .default (mkApp2 (mkConst ``Phantom) (mkConst `T) (mkConst `T.base)) <|
          mkForall `q .default (mkApp2 (mkConst ``Phantom) (mkConst `T) idBase) (mkConst `T) }] }]
    false

/-- `id T.base` becomes `Prop` -/
def patch : ConstantInfo → ConstantInfo :=
  mapConstInfoExprs <| Expr.replace fun e =>
    if e == idBase then some (mkSort 0) else none

run_meta addPatchedInductive wellFormed patch
