-- `«a.b»` is a name with one component, `a.b` a name with two.

def «a.b» : Prop := ∀ p : Prop, p → p
def a.b : Prop := ∀ p : Prop, p → p → p

theorem t1 : «a.b» := fun _ h => h
theorem t2 : a.b := fun _ h _ => h
