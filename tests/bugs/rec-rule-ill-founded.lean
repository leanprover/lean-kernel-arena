import Lean

/-!
Reproducer for `rec-rule-ill-founded.ndjson`.  The export of `T newRule boom` is
edited: the right-hand side of the rule of `T.rec` is replaced by the value of
`newRule`, the declaration of `T` is moved after the one of `other`, which it
now depends on, and `newRule` is dropped.
-/

inductive T : Type
  | a

noncomputable def pick (P : Bool → Prop) (h : Nonempty (Subtype P)) : Bool := (Classical.choice h).val

theorem pick_spec (P : Bool → Prop) (h : Nonempty (Subtype P)) : P (pick P h) := (Classical.choice h).property

theorem pick_congr (P Q : Bool → Prop) (h : Nonempty (Subtype P)) (h' : Nonempty (Subtype Q)) (e : P = Q) :
    pick P h = pick Q h' :=
  Eq.rec (motive := fun Q _ => ∀ h' : Nonempty (Subtype Q), pick P h = pick Q h') (fun _ => rfl) e h'

theorem tf (h : true = false) : False :=
  Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop) False True b) True.intro h

/-- Diaconescu's theorem -/
theorem myEm (p : Prop) : Or p (p → False) :=
  let U := fun b => b = true ∨ p
  let V := fun b => b = false ∨ p
  let hU : Nonempty (Subtype U) := ⟨⟨true, Or.inl rfl⟩⟩
  let hV : Nonempty (Subtype V) := ⟨⟨false, Or.inl rfl⟩⟩
  Or.rec (motive := fun _ => Or p (p → False))
    (fun hu => Or.rec (motive := fun _ => Or p (p → False))
      (fun hv => Or.inr fun hp =>
        have e : U = V := funext fun _ => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
        tf (Eq.rec (motive := fun b _ => true = b)
          (Eq.rec (motive := fun b _ => b = pick V hV) (pick_congr U V hU hV e) hu) hv))
      Or.inl (pick_spec V hV))
    Or.inl (pick_spec U hU)

structure Diff.{u} {α : Sort u} (x : α) where
  val : α
  ne : (∀ z : α, (z = x → False) → False) ∨ (val = x → False)

theorem exDiff.{u} {α : Sort u} (x : α) : Nonempty (Diff x) :=
  Or.rec (motive := fun _ => Nonempty (Diff x))
    (fun h => Exists.rec (motive := fun _ => Nonempty (Diff x)) (fun z hz => ⟨⟨z, Or.inr hz⟩⟩) h)
    (fun h => ⟨⟨x, Or.inl fun z hz => h ⟨z, hz⟩⟩⟩)
    (myEm (∃ z : α, z = x → False))

/-- maps `x` to an element different from `x`, if there is one -/
noncomputable def other.{u} {α : Sort u} (x : α) : α := (Classical.choice (exDiff x)).val

theorem other_ne (b : Bool) (h : other b = b) : False :=
  Or.rec (motive := fun _ => False)
    (fun hz => Bool.rec (motive := fun b => (∀ z : Bool, (z = b → False) → False) → False)
      (fun hz => hz true tf) (fun hz => hz false (fun e => tf (Eq.rec (motive := fun x _ => x = false) rfl e))) b hz)
    (fun hn => hn h) (Classical.choice (exDiff b)).ne

noncomputable def newRule.{u} : ∀ (motive : T → Sort u) (_ : motive T.a), motive T.a :=
  fun motive a => other (T.rec (motive := motive) a T.a)

open Lean in
set_option debug.skipKernelTC true in
run_meta do
  let b := mkApp3 (mkConst ``T.rec [1]) (.lam `x (mkConst ``T) (mkConst ``Bool) .default) (mkConst ``true) (mkConst ``T.a)
  let val := mkApp2 (mkConst ``other_ne) b (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) b)
  addDecl (.thmDecl { name := `boom, levelParams := [], type := mkConst ``False, value := val })
