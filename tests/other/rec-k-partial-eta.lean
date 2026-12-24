/-!
A recursor with rule K that lacks its index and its major premise, compared with a
variable.  The kernel eta-expands the partial application by every missing argument
up to the major premise, reduces it, and compares the result with the other side.
-/

-- the recursor on the right, a variable on the left
theorem t1 (p : Prop) (a : p) (g : {b : p} → a = b → Nat) :
    @g = @Eq.rec p a (fun _ _ => Nat) (g (Eq.refl a)) := rfl

-- the two sides exchanged
theorem t2 (p : Prop) (a : p) (g : (b : p) → a = b → Nat) :
    @Eq.rec p a (fun _ _ => Nat) (g a rfl) = g := rfl

-- the index in a type with one value
theorem t3 (a : Unit) (g : {b : Unit} → a = b → Nat) :
    @g = @Eq.rec Unit a (fun _ _ => Nat) (g (Eq.refl a)) := rfl

-- `HEq.rec`, which lacks its second index and its major premise
theorem t4 (a : True) (g : (b : True) → HEq a b → Nat) :
    g = @HEq.rec True a (fun {_} _ _ => Nat) (g a HEq.rfl) True := rfl
