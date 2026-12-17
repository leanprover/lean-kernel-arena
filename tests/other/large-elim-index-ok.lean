-- keep the index an index, instead of turning it into a parameter
set_option inductive.autoPromoteIndices false

/-- the field is the index itself -/
inductive P : Bool → Prop
  | mk (b : Bool) : P b

noncomputable def getB (b : Bool) (h : P b) : Bool := P.rec (motive := fun _ _ => Bool) (fun b => b) h

theorem getB_mk (b : Bool) : getB b (P.mk b) = b := rfl
