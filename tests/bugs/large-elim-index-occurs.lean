import Lean

/-!
Reproducer for `large-elim-index-occurs.ndjson`.  In the export of `boom` the
type of `P` is changed from `Bool → Type` to `Bool → Prop`; its recursor is left
as it is.
-/

/-- ignores its argument -/
def constTrue (_ : Bool) : Bool := true

inductive P : Bool → Type
  | mk (b : Bool) : P (constTrue b)

noncomputable def getB (h : P true) : Bool := P.rec (motive := fun _ _ => Bool) (fun b => b) h
theorem tf (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

open Lean in
set_option debug.skipKernelTC true in
run_meta do
  let mk (b : Expr) := mkApp (mkConst ``getB) (mkApp (mkConst ``P.mk) b)
  let (t, f) := (mkConst ``true, mkConst ``false)
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a b
  addDecl (.thmDecl { name := `irrel, levelParams := [], type := eq (mk t) (mk f), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mk t) })
  addDecl (.thmDecl { name := `boom, levelParams := [], type := mkConst ``False, value := mkApp (mkConst ``tf) (mkConst `irrel) })
