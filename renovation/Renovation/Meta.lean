import Lean
import Renovation.TestCaseEnv
import Renovation.AddConstInfo

open Lean Elab Term Command Meta
open Lean.Parser.Command

/-- Checks that the kernel indeed rejects `decl`. -/
def assertKernelRejects (decl : Declaration) : CoreM Unit := do
  -- Synchronously, unlike `addDecl`, which may check definitions in a separate task
  let accepted := ((← getEnv).toKernelEnv.addDecl (← getOptions) decl).toBool
  if accepted then
    throwError "the kernel accepts this bad declaration"

/-! Definitions and theorems, as in the tutorial -/

/--
Adds a test of a change that the toolchain does not have yet (an "ahead" test): a good declaration
that the kernel at hand rejects, added without checking it. Warns if the kernel accepts it after
all, as it should then be an ordinary test.
-/
def addAheadDecl (decl : Lean.Declaration) : CoreM Unit := do
  if ((← getEnv).toKernelEnv.addDecl (← getOptions) decl).toBool then
    logWarning "the kernel accepts this test of a change ahead of the toolchain; make it an ordinary one"
  withOptions (fun o => debug.skipKernelTC.set o true) do
    addDecl decl

/--
Adds `decl` as a test case: a good one must be accepted by the kernel, a bad one rejected. With
`edits`, the export is edited (see `TestCase.edits`) and the test registered with outcome
`registered` instead.
-/
def addTestCaseDeclCore (descr? : Option String) (decl : Lean.Declaration) (outcome : Outcome)
    (ahead := false) (edits : List (String × String) := []) (registered := outcome) :
    CoreM Unit := do
  match outcome with
  | .good => if ahead then addAheadDecl decl else addDecl decl
  | .bad =>
    assertKernelRejects decl
    withOptions (fun o => debug.skipKernelTC.set o true) do
      addDecl decl
  registerTestCase {
    decls := decl.getNames.toArray
    outcome := registered
    description := descr?
    edits
  }

open TSyntax.Compat in
def getDescr (descr? : Option (TSyntax ``plainDocComment)) : CoreM (Option String) := do
  let descrStr? ← descr?.mapM (getDocStringText ·)
  return descrStr?.map (·.trimAscii.copy)

open TSyntax.Compat in -- due to plainDocComments vs. docComment
def elabAndAddTestCaseDecl (descr? : Option (TSyntax ``plainDocComment)) (name : TSyntax ``declId)
    (type : Term) (value : Term) (outcome : Outcome) (declKind : ConstantKind) (ahead := false)
    (edits : List (String × String) := []) (registered := outcome) :
    CommandElabM Unit := liftTermElabM do
  let descrStr? ← getDescr descr?
  let (declName, lparams) ← match name with
    | `(declId| $n:ident) => pure (n.getId, [])
    | `(declId| $n:ident.{ $[$ls:ident],* }) => pure (n.getId, ls.toList.map (·.getId))
    | _ => throwUnsupportedSyntax
  withLevelNames lparams do
    let typeExpr ← elabTermAndSynthesize type none
    let valueExpr ← elabTermAndSynthesize value (some typeExpr)
    Term.synthesizeSyntheticMVarsNoPostponing
    let typeExpr ← instantiateMVars typeExpr
    if typeExpr.hasMVar then
      throwError "Failed to elaborate type, has remaining metavariables:{indentD typeExpr}"
    let valueExpr ← instantiateMVars valueExpr
    if valueExpr.hasMVar then
      throwError "Failed to elaborate value, has remaining metavariables:{indentD valueExpr}"
    let decl ← match declKind with
      | .defn => pure <| .defnDecl {
          name := declName, levelParams := lparams, type := typeExpr, value := valueExpr
          hints := .opaque, safety := .safe }
      | .thm => pure <| .thmDecl {
          name := declName, levelParams := lparams, type := typeExpr, value := valueExpr }
      | _ => throwError "Unsupported declaration kind in test case: {repr declKind}"
    addTestCaseDeclCore descrStr? decl outcome (ahead := ahead) (edits := edits) (registered := registered)

elab descr?:(plainDocComment)? "good_def " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.defn

elab descr?:(plainDocComment)? "bad_def " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.bad ConstantKind.defn

elab descr?:(plainDocComment)? "good_thm " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.thm

elab descr?:(plainDocComment)? "bad_thm " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.bad ConstantKind.thm

/--
A theorem that the kernel accepts, whose export is then edited (`export_edit "old" => "new"`, see
`TestCase.edits`): a bad test of how a checker reads the export.
-/
elab descr?:(plainDocComment)? "bad_edited_thm " name:declId ":" type:term ":=" value:term
    edits:(" export_edit " str " => " str)+ : command => do
  let edits := edits.toList.map fun e => (e.raw[1].isStrLit?.get!, e.raw[3].isStrLit?.get!)
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.thm (edits := edits)
    (registered := .bad)

/-- Like `bad_edited_thm`, for an edit that a checker must accept. -/
elab descr?:(plainDocComment)? "good_edited_thm " name:declId ":" type:term ":=" value:term
    edits:(" export_edit " str " => " str)+ : command => do
  let edits := edits.toList.map fun e => (e.raw[1].isStrLit?.get!, e.raw[3].isStrLit?.get!)
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.thm (edits := edits)

/-- A good theorem testing a change ahead of the toolchain; see `addAheadDecl`. -/
elab descr?:(plainDocComment)? "ahead_good_thm " name:declId ":" type:term ":=" value:term : command => do
  elabAndAddTestCaseDecl descr? name type value Outcome.good ConstantKind.thm (ahead := true)

/-! Raw declarations, as in the tutorial -/

open TSyntax.Compat in -- due to plainDocComments vs. docComment
def elabRawTestDecl (descr? : Option (TSyntax ``plainDocComment)) (decl : Term) (outcome : Outcome) :
    CommandElabM Unit := liftTermElabM do
  let expectedType := Lean.mkConst ``Lean.Declaration
  let declExpr ← elabTerm decl (some expectedType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let declExpr ← instantiateMVars declExpr
  let decl ← unsafe Meta.evalExpr Declaration expectedType declExpr
  addTestCaseDeclCore (← getDescr descr?) decl outcome

elab descr?:(plainDocComment)? "good_decl " decl:term : command => do
  elabRawTestDecl descr? decl .good

elab descr?:(plainDocComment)? "bad_decl " decl:term : command => do
  elabRawTestDecl descr? decl .bad

section Unchecked

/-- An elaborator that just inserts the term, without regard for the actual type needed here -/
syntax (name := unchecked) "unchecked " term : term

@[term_elab «unchecked»]
def elabUnchecked : TermElab := fun stx expectedType? => do
  match stx with
  | `(unchecked $t) =>
    let some expectedType := expectedType? |
      tryPostpone
      throwError "invalid 'unchecked', expected type required"
    let e ← elabTerm t none
    let mvar ← mkFreshExprMVar expectedType MetavarKind.syntheticOpaque
    mvar.mvarId!.assign e
    return mvar
  | _ => throwUnsupportedSyntax

end Unchecked

/--
`proj% S i e` is the primitive projection `Expr.proj S i e`, the `i`th field (counting from 0) of
`e : S ...`. The inductive types here are declared without structure information, so the usual
`e.1` notation does not apply to them.
-/
syntax (name := projPrim) "proj% " ident num term:max : term

@[term_elab projPrim]
def elabProjPrim : TermElab := fun stx _ => do
  match stx with
  | `(proj% $s:ident $i:num $e) =>
    let some (.inductInfo _) := (← getEnv).find? s.getId |
      throwError "proj%: {s.getId} is not an inductive type"
    return .proj s.getId i.getNat (← elabTerm e none)
  | _ => throwUnsupportedSyntax

/-! Inductive types with explicit flags -/

/-- The feature flags of an inductive type ([Lean PR #16595](https://github.com/leanprover/lean4/pull/16595)). They are all off by default. -/
structure Flags where
  isImpredicative : Bool := false
  isK : Bool := false
  hasProjections : Bool := false
  hasEta : Bool := false
  hasLargeElim : Bool := false
  deriving Inhabited, Repr

/-- An inductive block as elaborated, with the flags that the elaborator chose. -/
structure Block where
  levelParams : List Name
  numParams : Nat
  types : List InductiveType

/--
Elaborates an `inductive` command (or a `mutual` block of them) with the usual elaborator, and
returns the declaration that it sent to the kernel, without keeping anything in the environment.
-/
def scratchElabInductive (cmd : Syntax) : CommandElabM Block := do
  -- The names of the types, in the order of the source
  let names : Array Name := Id.run do
    let mut names := #[]
    for s in cmd.topDown do
      if s.isOfKind ``Lean.Parser.Command.inductive then
        names := names.push s[1][0].getId
    return names
  if names.isEmpty then throwError "no inductive type in{indentD cmd}"
  let env ← getEnv
  -- Skip the auxiliary constructions, some of which do not cope with all flags
  let opts := (← getOptions)
    |>.set `genInjectivity false |>.set `genSizeOfSpec false
    |>.set `bootstrap.inductiveCheckResultingUniverse false
  withScope (fun sc => { sc with opts }) do
    elabCommand cmd
  let env' ← getEnv
  setEnv env
  -- The elaborator may have split a mutual block; it is sent to the kernel as one block here
  let types ← names.toList.mapM fun n => do
    let some (.inductInfo w) := env'.find? n | throwError "missing inductive {n}"
    let ctors ← w.ctors.mapM fun c => do
      let some (.ctorInfo cv) := env'.find? c | throwError "missing constructor {c}"
      pure ({ name := c, type := cv.type } : Constructor)
    pure ({ name := n, type := w.type, ctors, isImpredicative := w.isImpredicative,
            isK := w.isK, hasProjections := w.hasProjections, hasEta := w.hasEta,
            hasLargeElim := w.hasLargeElim } : InductiveType)
  let some (.inductInfo v) := env'.find? names[0]! | unreachable!
  for n in names do
    let some (.inductInfo w) := env'.find? n | unreachable!
    unless w.levelParams == v.levelParams && w.numParams == v.numParams do
      throwError "the types of the block differ in their universe parameters or parameters"
  return { levelParams := v.levelParams, numParams := v.numParams, types }

def Lean.InductiveType.setFlags (t : InductiveType) (f : Flags) : InductiveType :=
  { t with isImpredicative := f.isImpredicative, isK := f.isK, hasProjections := f.hasProjections,
           hasEta := f.hasEta, hasLargeElim := f.hasLargeElim }

def Block.toDecl (b : Block) (flags : Name → Flags) : Declaration :=
  .inductDecl b.levelParams b.numParams (b.types.map fun t => t.setFlags (flags t.name)) false

/-- Replaces the result sort `Sort l` of `∀ ..., Sort l` by `Sort (max 1 l)`. -/
partial def liftResultSort : Expr → Expr
  | .forallE n d b bi => .forallE n d (liftResultSort b) bi
  | .sort l => .sort (mkLevelMax' (mkLevelSucc .zero) l).normalize
  | e => e

/--
Elaborates the flags of a test: either `{ ... } : Flags`, used for all types of the block, or a
list `[(`A, { ... }), ...]` for each type (types not listed get all flags off).
-/
def elabFlags (stx : Term) : TermElabM (Name → Flags) := do
  if stx.raw.isOfKind `«term[_]» then
    let ty := mkApp (mkConst ``List [0]) <|
      mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Name) (mkConst ``Flags)
    let e ← elabTermEnsuringType stx ty
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let l ← unsafe Meta.evalExpr (List (Name × Flags)) ty e
    return fun n => (l.lookup n).getD {}
  else
    let e ← elabTermEnsuringType stx (mkConst ``Flags)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let f ← unsafe Meta.evalExpr Flags (mkConst ``Flags) e
    return fun _ => f

def flagsOf (d : Declaration) (n : Name) : Option InductiveType :=
  match d with
  | .inductDecl _ _ ts _ => ts.find? (·.name == n)
  | _ => none

/--
The constants that a kernel lacking the check that rejects `bad` would produce: those the kernel
produces for `wellFormed` (which has the same names and constructors), with the types and flags of
the inductive types taken from `bad`, and the recursors' `k` from the flags of `bad`.
-/
def badInductiveConsts (bad wellFormed : Declaration) : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  try
    addDecl wellFormed
    let added := (← getEnv).constants.map₂.toArray.filter (!env.contains ·.1)
    let firstIsK := match bad with
      | .inductDecl _ _ (t :: _) _ => t.isK
      | _ => false
    return added.map fun (_, ci) => match ci with
      | .inductInfo v =>
        match flagsOf bad v.name with
        | some t => .inductInfo { v with
            type := t.type, isImpredicative := t.isImpredicative, isK := t.isK,
            hasProjections := t.hasProjections, hasEta := t.hasEta, hasLargeElim := t.hasLargeElim }
        | none => ci
      | .recInfo v => .recInfo { v with k := firstIsK }
      | ci => ci
  finally
    setEnv env

syntax (name := goodInductive) (plainDocComment)? "good_inductive " term " in " command : command

syntax (name := badInductive) (plainDocComment)? "bad_inductive " term
  (" via " term)? (" lifted")? (" patch " term)? (" corner_case")? " in " command : command

@[command_elab goodInductive]
def elabGoodInductive : CommandElab := fun stx => do
  let descr? : Option (TSyntax ``plainDocComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let block ← scratchElabInductive stx[4]
  liftTermElabM do
    let flags ← elabFlags ⟨stx[2]⟩
    let decl := block.toDecl flags
    addDecl decl
    registerTestCase {
      decls := (block.types.map (·.name)).toArray
      outcome := .good
      description := ← getDescr descr?
    }

/--
`bad_inductive flags via wfFlags lifted patch f in cmd`: the inductive block `cmd`, with the given
flags, which the kernel rejects. The constants of the test are produced from the block with
`wfFlags` instead (which the kernel accepts), see `badInductiveConsts`; with `lifted`, the result
sort of the latter is raised to `Sort (max 1 l)`, so that it may have large elimination. Finally,
`patch : ConstantInfo → ConstantInfo` is applied to all constants, if given; the declaration itself
is then not required to be rejected by the kernel.
-/
@[command_elab badInductive]
def elabBadInductive : CommandElab := fun stx => do
  let descr? : Option (TSyntax ``plainDocComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let block ← scratchElabInductive stx[8]
  liftTermElabM do
    let flags ← elabFlags ⟨stx[2]⟩
    let wfFlags ← if stx[3].isNone then pure flags else elabFlags ⟨stx[3][1]⟩
    let doLift := !stx[4].isNone
    let decl := block.toDecl flags
    let wfBlock := if doLift then
        { block with types := block.types.map fun t => { t with type := liftResultSort t.type } }
      else block
    let wellFormed := wfBlock.toDecl wfFlags
    let mut cis ← badInductiveConsts decl wellFormed
    if stx[5].isNone then
      assertKernelRejects decl
    else
      let ty := Expr.forallE `ci (mkConst ``ConstantInfo) (mkConst ``ConstantInfo) .default
      let e ← elabTermEnsuringType (⟨stx[5][1]⟩ : Term) ty
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let f ← unsafe Meta.evalExpr (ConstantInfo → ConstantInfo) ty e
      cis := cis.map f
    addConstInfos cis
    registerTestCase {
      decls := (block.types.map (·.name)).toArray
      outcome := .bad
      cornerCase := !stx[6].isNone
      description := ← getDescr descr?
    }

/-! Helpers for patches -/

def ConstantInfo.mapInduct (f : InductiveVal → InductiveVal) : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo (f v)
  | ci => ci

def ConstantInfo.mapRec (f : RecursorVal → RecursorVal) : ConstantInfo → ConstantInfo
  | .recInfo v => .recInfo (f v)
  | ci => ci

/--
Turns a recursor with large elimination into one that eliminates only into `Prop`, by setting its
motive's universe parameter (the first one) to zero. It keeps its reduction rules.
-/
def RecursorVal.motiveToProp (v : RecursorVal) : RecursorVal :=
  match v.levelParams with
  | u :: us =>
    let inst (e : Expr) := e.instantiateLevelParams [u] [.zero]
    { v with levelParams := us, type := inst v.type,
             rules := v.rules.map fun r => { r with rhs := inst r.rhs } }
  | [] => v

/-! Universe level comparison -/

/-- The universe parameters of `ls`, in a fixed order. -/
def levelParamsOf (ls : List Level) : List Name :=
  let rec go : Level → NameSet → NameSet
    | .param n, s => s.insert n
    | .succ l, s => go l s
    | .max a b, s | .imax a b, s => go b (go a s)
    | _, s => s
  let s := ls.foldl (fun s l => go l s) {}
  [`u, `v, `w].filter s.contains

/--
A test of the level equation `l₁ = l₂`: a definition of type `Sort (l₁ + 1)` whose value is
`Sort l₂`.
-/
def levelEqTest (name : Name) (outcome : Outcome) (descr : String) (l₁ l₂ : Level) : CoreM Unit := do
  let decl : Declaration := .defnDecl {
    name, levelParams := levelParamsOf [l₁, l₂], type := .sort (.succ l₁), value := .sort l₂
    hints := .opaque, safety := .safe }
  addTestCaseDeclCore descr decl outcome

/--
A test of the level inequality `l₂ ≤ l₁`: an inductive type in `Sort (l₁ + 1)` whose constructor
has a field of type `Sort l₂`, which is allowed if `l₂ + 1 ≤ l₁ + 1`.
-/
def levelLeTest (name : Name) (outcome : Outcome) (descr : String) (l₁ l₂ : Level) : CoreM Unit := do
  let ps := levelParamsOf [l₁, l₂]
  let mkDecl (l : Level) : Declaration := .inductDecl ps 0 [{
    name, type := .sort (.succ l)
    ctors := [{ name := name ++ `mk
                type := .forallE `x (.sort l₂) (.const name (ps.map .param)) .default }]
    isImpredicative := false, isK := false, hasProjections := true, hasEta := true
    hasLargeElim := true }] false
  let decl := mkDecl l₁
  match outcome with
  | .good => addDecl decl
  | .bad =>
    assertKernelRejects decl
    -- The constants of the same type in `Sort (max l₁ l₂ + 1)`, which the kernel accepts, with the
    -- type of `decl`
    addConstInfos (← badInductiveConsts decl (mkDecl (.max l₁ l₂)))
  registerTestCase { decls := #[name], outcome, description := descr }
