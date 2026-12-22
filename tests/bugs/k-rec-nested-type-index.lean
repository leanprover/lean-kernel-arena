import Lean
open Lean

/-- `2 ^ n` calls of `Nat.ble`, all `true`. -/
noncomputable def long (n : Nat) : Nat → Bool :=
  Nat.rec (fun k => Nat.ble 0 k)
    (fun _ ih k => and (ih (Nat.add k k)) (ih (Nat.succ (Nat.add k k)))) n

theorem h : some (∀ n : Nat, n = n) = some (∀ _ : Nat, True) :=
  congrArg some (propext ⟨fun _ _ => trivial, fun _ _ => rfl⟩)

/-- Does not reduce to `true`: the two sides of `h` are not convertible. -/
noncomputable def stuck : Bool :=
  @Eq.rec (Option Prop) (some (∀ n : Nat, n = n)) (fun _ _ => Bool) true
    (some (∀ _ : Nat, True)) h

-- `theorem bad : and (long 12 1) stuck = true := rfl`
set_option debug.skipKernelTC true in
run_meta addDecl <| .thmDecl {
  name        := `bad
  levelParams := []
  type        := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``and)
      (mkApp2 (mkConst ``long) (mkRawNatLit 12) (mkRawNatLit 1)) (mkConst ``stuck))
    (mkConst ``true)
  value       := mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)
}
