import Lean
open Lean Elab Command Meta

/-- `add_bad n : lhs = rhs` adds the theorem `n` with the proof `Eq.refl rhs`, unchecked, after
making sure that the kernel rejects it with a type mismatch. -/
elab "add_bad " n:ident " : " t:term : command => liftTermElabM do
  let type ← instantiateMVars (← Term.elabTermAndSynthesize t (mkSort .zero))
  let some (_, _, rhs) := type.eq? | throwError "not an equation"
  let decl := .thmDecl { name := n.getId, levelParams := [], type, value := ← mkEqRefl rhs }
  match (← getEnv).toKernelEnv.addDecl (← getOptions) decl with
  | .ok _ => throwError "the kernel accepts this bad declaration"
  | .error (.declTypeMismatch ..) => pure ()
  | .error e => throwError "rejected for another reason: {e.toMessageData (← getOptions)}"
  withOptions (debug.skipKernelTC.set · true) do addDecl decl
