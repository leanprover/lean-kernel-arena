import Lean
open Lean Meta Elab Command

-- `Nat.shiftLeft 1 (2^64)` is 2^(2^64), far too large to compute. This claims it
-- is `0`, which is false. The elaborator would refuse the proof, so it is added
-- with the kernel check skipped; the checkers under test must reject it.
run_cmd liftTermElabM do
  let lhs := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit 1) (mkRawNatLit 18446744073709551616)
  let ty ← mkEq lhs (mkRawNatLit 0)
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := `natShiftLeftOneHuge, levelParams := [], type := ty,
                        value := ← mkEqRefl (mkRawNatLit 0) })
