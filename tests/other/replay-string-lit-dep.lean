/-- Needs the string literal to be unfolded to `String.ofList [Char.ofNat 97]`,
but mentions neither `String.ofList` nor `Char.ofNat`. -/
theorem litUnfold :
    (String.rec (motive := fun _ => Nat) (fun _ _ => 0) "a" : Nat) = 0 := rfl
