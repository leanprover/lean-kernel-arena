/-!
The statement and the proof mention `Quot.lift` and `Quot.mk`, but not `Quot`.
Whether a theorem is replayed before `Quot` depends on the hash of its name, so
there are several.
-/

variable (r : Bool → Bool → Prop) (f : Bool → Bool) (h : ∀ a b, r a b → f a = f b) (a : Bool)

theorem liftMk1 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk2 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk3 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk4 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk5 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk6 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk7 : Quot.lift f h (Quot.mk r a) = f a := rfl
theorem liftMk8 : Quot.lift f h (Quot.mk r a) = f a := rfl
