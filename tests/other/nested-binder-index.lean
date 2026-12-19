-- The index of the nested occurrence is bound inside the argument of `∃`.
inductive Reach (α : Type) : Nat → Prop
  | zero : Reach α 0
  | step (h : ∃ n, Reach α n) : Reach α 1

theorem reachOne (α : Type) : Reach α 1 := .step ⟨0, .zero⟩
