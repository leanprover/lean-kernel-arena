import Lean
open Lean Meta Elab Command

-- `Nat.pow 2 (2^64)` is far too large to compute. This claims it is `0`, which
-- is false. The kernel refuses to evaluate it, so the declaration is added with
-- the kernel check skipped; the checkers under test must reject it.
run_cmd liftTermElabM do
  let lhs := mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit (2^64))
  let ty ← mkEq lhs (mkRawNatLit 0)
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := `natPowTwoHuge, levelParams := [], type := ty,
                        value := ← mkEqRefl (mkRawNatLit 0) })
