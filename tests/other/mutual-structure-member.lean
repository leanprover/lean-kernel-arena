mutual
/-- one constructor: projections are allowed -/
inductive Label : Type
  | mk (val : Bool) : Label
inductive Chain : Type
  | nil : Chain
  | cons (a : Label) (tail : Chain) : Chain
end

def Label.get (a : Label) : Bool := a.1

theorem Label.get_mk (b : Bool) : (Label.mk b).get = b := rfl
