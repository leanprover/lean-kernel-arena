-- Recursors without computation rules, in a block with several recursors.

inductive Hollow (α : Type) : Type

-- `Tree.rec_1`, for the auxiliary type `Hollow Tree`, has no rules.
inductive Tree : Type
  | leaf : Tree
  | node (a : Hollow Tree) : Tree

-- Neither recursor has rules.
mutual
inductive Nix : Type
inductive Nada : Type
end

noncomputable def Tree.isLeaf (t : Tree) : Bool :=
  Tree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) true (fun _ _ => false) t

theorem Tree.isLeaf_leaf : Tree.leaf.isLeaf = true := rfl

theorem nixNada (x : Nix) (y : Nada) : x = x ∧ y = y :=
  ⟨Nix.rec (motive_1 := fun x => x = x) (motive_2 := fun _ => True) x,
   Nada.rec (motive_1 := fun _ => True) (motive_2 := fun y => y = y) y⟩
