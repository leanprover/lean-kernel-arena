import Lean
open Lean

/-!
The argument of a nested occurrence names a constructor of the type being declared:

    inductive Phantom (A : Type) (a : A) : Type
      | mk
    inductive T : Type
      | base : T
      | mk : Phantom T T.base → T

The elaborator does not let a constructor's type name another constructor, so `T` is
given to the kernel directly.
-/

inductive Phantom (A : Type) (a : A) : Type
  | mk

run_meta addDecl <| .inductDecl [] 0 [{
  name := `T
  type := mkSort 1
  ctors := [
    { name := `T.base, type := mkConst `T },
    { name := `T.mk
      type := mkForall `p .default (mkApp2 (mkConst ``Phantom) (mkConst `T) (mkConst `T.base))
        (mkConst `T) }] }] false

noncomputable def T.isBase (t : T) : Bool :=
  T.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit) true (fun _ _ => false) () t

theorem T.isBase_mk : (T.mk .mk).isBase = false := rfl
