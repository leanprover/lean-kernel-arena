/-- Used only in the type of `U`, the second type of the mutual block below. -/
inductive I : Type where
  | z

mutual
inductive T : Type where
  | mk
inductive U : I → Type where
end
