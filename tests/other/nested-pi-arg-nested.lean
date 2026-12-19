-- The argument of the container is a function type whose codomain is another
-- nested occurrence: `List (Nat → List T)` makes two auxiliary types.
inductive T : Type
  | mk : List (Nat → List T) → T

noncomputable def T.depth (t : T) : Nat :=
  T.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (motive_3 := fun _ => Nat)
    (fun _ ih => ih + 1) 0 (fun _ _ ihh iht => ihh 0 + iht) 0 (fun _ _ ihh iht => ihh + iht) t

theorem T.depth_two : (T.mk [fun _ => [T.mk []]]).depth = 2 := rfl
