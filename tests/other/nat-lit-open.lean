import Lean
open Lean Meta Elab Command

/-!
Nat literals next to a variable.

The kernel computes a `Nat` operation natively only if both arguments are
literals. In these statements one argument contains a variable, so a checker
has to use the defining equations of the operation, on a literal that is too
large to be counted down.

The statements are added with `addDecl`, proved by `Eq.refl` of the left-hand
side, because the elaborator gives up on some of them. The kernel does check
them here.
-/

/-- Adds `name : ∀ x, lhs = rhs := fun x => Eq.refl lhs`. -/
def addOpenEq (name : Name) (ty : Expr) (lhs rhs : Expr → Expr) : CommandElabM Unit :=
  liftTermElabM <| withLocalDeclD `x (mkConst ``Nat) fun x => do
    let u ← getLevel ty
    let type := mkApp3 (mkConst ``Eq [u]) ty (lhs x) (rhs x)
    let value := mkApp2 (mkConst ``Eq.refl [u]) ty (lhs x)
    addDecl <| .thmDecl {
      name, levelParams := []
      type := ← mkForallFVars #[x] type
      value := ← mkLambdaFVars #[x] value }

def nat : Expr := mkConst ``Nat
def bin (op : Name) (a b : Expr) : Expr := mkApp2 (mkConst op) a b
def lit (n : Nat) : Expr := mkRawNatLit n

-- `Nat.beq (x + 5000) 3 = false`
run_cmd (addOpenEq `natLitOffsetBeq (mkConst ``Bool)
  (fun x => bin ``Nat.beq (bin ``Nat.add x (lit 5000)) (lit 3))
  (fun _ => mkConst ``Bool.false))

-- `pred (x + 5000) = x + 4999`
run_cmd (addOpenEq `natLitOffsetPred nat
  (fun x => mkApp (mkConst ``Nat.pred) (bin ``Nat.add x (lit 5000)))
  (fun x => bin ``Nat.add x (lit 4999)))

-- `x * 2^64 = x * (2^64 - 1) + x`
run_cmd (addOpenEq `natLitOpenMul nat
  (fun x => bin ``Nat.mul x (lit (2^64)))
  (fun x => bin ``Nat.add (bin ``Nat.mul x (lit (2^64 - 1))) x))

-- `x - 2^64 = pred (x - (2^64 - 1))`
run_cmd (addOpenEq `natLitOpenSub nat
  (fun x => bin ``Nat.sub x (lit (2^64)))
  (fun x => mkApp (mkConst ``Nat.pred) (bin ``Nat.sub x (lit (2^64 - 1)))))
