import Lean
open Lean Meta

/-!
The declarations that `gen.py` exports, each with `my` in the name of the forged definition.
`gen.py` then drops the `my`. Before that, every `bad_*` is ill-typed for every checker: the
lemma that it uses says that the forged definition is constant, and `bad_*` is a proof of
`True` stated as `False`.
-/

/-- `True` for `Nat.zero`, `False` for a successor. -/
def isZero (n : Nat) : Prop := Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) n

/-- `True` for `false`, `False` for `true`. -/
def boolIsFalse (b : Bool) : Prop := Bool.rec (motive := fun _ => Prop) True False b

/-- `True` for the empty string, `False` for any other one. -/
def isEmpty (s : String) : Prop := isZero s.toByteArray.size

def Nat.myBle : Nat → Nat → Bool := fun _ _ => Bool.false
theorem bleLemma (n m : Nat) : Bool.false = Nat.myBle n m := rfl

def Nat.myShiftRight : Nat → Nat → Nat := fun _ _ => Nat.zero
theorem shiftRightLemma (n m : Nat) : Nat.zero = Nat.myShiftRight n m := rfl

/-- Not the `go` of `Nat.div`: it returns `0` rather than recursing. -/
def Nat.myDiv.go (y : Nat) (_hy : LT.lt 0 y) (fuel x : Nat) (_hfuel : LT.lt x fuel) : Nat :=
  Nat.zero

set_option bootstrap.genMatcherCode false in
/-- The definition of `Nat.div`, unchanged except that it calls the `go` above. -/
@[irreducible] def Nat.myDiv (x y : @& Nat) : Nat :=
  dite (LT.lt 0 y) (fun hy => Nat.myDiv.go y hy (Nat.succ x) x (Nat.lt_succ_self _)) (fun _ => 0)

unseal Nat.myDiv in
theorem divLemma (n : Nat) : Nat.zero = Nat.myDiv n (nat_lit 1) := rfl

def ByteArray.mySize : ByteArray → Nat := fun _ => Nat.zero
theorem sizeLemma (b : ByteArray) : Nat.zero = ByteArray.mySize b := rfl

def ByteArray.myGetAsNat! : ByteArray → Nat → Nat := fun _ _ => Nat.zero
theorem getLemma (b : ByteArray) (i : Nat) : Nat.zero = ByteArray.myGetAsNat! b i := rfl

/-- The empty string, without a string literal: an export with one has the real `String.ofList`. -/
noncomputable def String.myOfList : List Char → String := fun _ => ⟨List.utf8Encode [], .intro [] rfl⟩
theorem ofListLemma (l : List Char) : String.myOfList [] = String.myOfList l := rfl

/-- Adds `name : False`, unchecked: `True.intro : pred a`, transported along `lemma args`, which
proves `a = x`. -/
def addBad (name lem pred : Name) (args : Array Expr) : MetaM Unit := do
  let h := mkAppN (mkConst lem) args
  let some (ty, a, x) := (← inferType h).eq? | throwError "not an equation"
  let motive ← withLocalDeclD `x ty fun y => do
    withLocalDeclD `h (← mkEq a y) fun h => mkLambdaFVars #[y, h] (mkApp (mkConst pred) y)
  let value := mkAppN (mkConst ``Eq.rec [0, 1]) #[ty, a, motive, mkConst ``True.intro, x, h]
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst ``False, value })

run_meta do
  let n (k : Nat) := mkRawNatLit k
  let bytes := .lit (.byteArrayVal (ByteArray.mk #[97]))
  let chars ← mkListLit (mkConst ``Char) [mkApp (mkConst ``Char.ofNat) (n 97)]
  addBad `bad_ble ``bleLemma ``boolIsFalse #[n 0, n 0]
  addBad `bad_shiftRight ``shiftRightLemma ``isZero #[n 1, n 0]
  addBad `bad_div ``divLemma ``isZero #[n 1]
  addBad `bad_size ``sizeLemma ``isZero #[bytes]
  addBad `bad_get ``getLemma ``isZero #[bytes, n 0]
  addBad `bad_ofList ``ofListLemma ``isEmpty #[chars]

/-! What a checker that trusts the name computes, so that `bad_*` is `False` for it. -/
example : boolIsFalse (Nat.ble (nat_lit 0) (nat_lit 0)) = False := rfl
example : isZero (Nat.shiftRight (nat_lit 1) (nat_lit 0)) = False := rfl
example : Nat.div (nat_lit 1) (nat_lit 1) = nat_lit 1 := by decide +kernel
example : isEmpty (String.ofList [Char.ofNat (nat_lit 97)]) = False := rfl
