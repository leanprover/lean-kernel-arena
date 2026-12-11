import Lean
import Renovation.Export

open Lean

inductive Outcome where | good | bad

structure TestCase where
  decls : Array Name
  outcome : Outcome
  description : Option String
  /-- Replacements in the text of the export, each of a text that occurs exactly once. -/
  edits : List (String × String) := []

initialize testCaseCounter : EnvExtension Nat ←
  registerEnvExtension (pure 1) (asyncMode := .sync)

def bumpTestCaseCounter [Monad m] [MonadEnv m] : m Nat := do
  let n := testCaseCounter.getState (← getEnv)
  setEnv <| testCaseCounter.setState (← getEnv) (n + 1)
  pure n

/-- Writes the test case to `$OUT/good/` or `$OUT/bad/`, if `$OUT` is set. -/
def registerTestCase (testCase : TestCase) : CoreM Unit := do
  let n ← bumpTestCaseCounter
  let some outdir ← IO.getEnv "OUT" | return ()
  let outdir := System.FilePath.mk outdir
  let nStr :=
    let s := toString n
    let zeros : String := String.ofList (List.replicate (3 - s.length) '0')
    zeros ++ s
  let testname := s!"{nStr}_{testCase.decls.back!.toString}"
  let subdir := match testCase.outcome with
    | Outcome.good => "good"
    | Outcome.bad  => "bad"
  IO.FS.createDirAll (outdir / subdir)
  let filename := (outdir / subdir / testname).addExtension "ndjson"
  let infofilename := (outdir / subdir / testname).addExtension "info.json"
  IO.println s!"Writing {filename}"
  let h ← IO.FS.Handle.mk filename .write
  let stream := IO.FS.Stream.ofHandle h
  IO.withStdout stream do
    exportDeclsFromEnv (← getEnv) testCase.decls
  h.flush
  unless testCase.edits.isEmpty do
    let mut text ← IO.FS.readFile filename
    for (old, new) in testCase.edits do
      let n := (text.splitOn old).length - 1
      unless n == 1 do
        throwError "the export has {n} occurrences of {old}, not one"
      text := text.replace old new
    IO.FS.writeFile filename text
  if let some descr := testCase.description then
    IO.FS.writeFile infofilename <| Json.pretty <| .mkObj [ ("description", .str descr) ]
