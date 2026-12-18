mutual
/-- lists of odd length -/
inductive OddList (α : Type) : Type
  | cons (a : α) (tail : EvenList α) : OddList α
/-- lists of even length -/
inductive EvenList (α : Type) : Type
  | nil : EvenList α
  | cons (a : α) (tail : OddList α) : EvenList α
end

/-- The container is the *second* type of its mutual block. -/
inductive EvenTree : Type
  | node (children : EvenList EvenTree) : EvenTree

mutual
inductive Single (α : Type) : Type
  | mk (a : α) : Single α
inductive Wrapped (α : Type) : Type
  | mk (a : Single α) : Wrapped α
end

/-- The container does not refer to the other type of its mutual block. -/
inductive SingleTree : Type
  | leaf : SingleTree
  | node (child : Single SingleTree) : SingleTree
