import Lean
open Lean

/-- an `OfNat Nat 65` instance whose value is `7` -/
def seven : OfNat Nat 65 := ⟨7⟩

-- Lean proves the two sides different: `String.ofList [Char.ofNat 7] ≠ "A"`.
example : String.ofList [Char.ofNat (@OfNat.ofNat Nat 65 seven)] ≠ String.ofList [Char.ofNat 65] := by decide

-- false: the left side is `String.ofList [Char.ofNat 7]`, the right side is `"A"`
set_option debug.skipKernelTC true in
run_meta do
  let s (inst : Expr) : MetaM Expr := do
    return mkApp (mkConst ``String.ofList) (← Meta.mkListLit (mkConst ``Char)
      [mkApp (mkConst ``Char.ofNat) (mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit 65) inst)])
  let lhs ← s (mkConst ``seven)
  let rhs ← s (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 65))
  addDecl (.thmDecl { name := `bad, levelParams := [], type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl lhs })
