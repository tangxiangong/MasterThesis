import CNSAV
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut theorems := 0
  for file in ← System.FilePath.readDir "CNSAV" do
    if file.path.extension == some "lean" then
      let modName := Name.str `CNSAV (file.path.fileStem.getD "")
      unless env.allImportedModuleNames.contains modName do
        throwError "Proof module omitted from audit: {modName}"
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if (`CNSAV).isPrefixOf env.allImportedModuleNames[idx.toNat]! then
      if info.isAxiom then
        throwError "Project axiom: {name}"
      roots := roots.push name
      if info matches .thmInfo _ then
        theorems := theorems+1
  if theorems == 0 then throwError "No CNSAV theorems found"
  let (_, dependencies) := ((roots.forM CollectAxioms.collect).run env).run {}
  for axiomName in dependencies.axioms do
    unless allowed.contains axiomName do
      let offending ← roots.findM? fun name => do
        let axioms ← collectAxioms name
        pure (axioms.contains axiomName)
      throwError "{offending} depends on {axiomName}"
  logInfo m!"Checked {roots.size} CNSAV declarations, including {theorems} theorems. Only propext, Classical.choice and Quot.sound are allowed."
