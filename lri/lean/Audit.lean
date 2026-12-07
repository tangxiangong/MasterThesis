import LRISAV
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    if (`LRISAV).isPrefixOf env.allImportedModuleNames[idx.toNat]! then some name else none
  let theorems := roots.filter fun name => (env.find? name).any (· matches .thmInfo _)
  for file in ← System.FilePath.readDir "LRISAV" do
    if file.path.extension == some "lean" then
      let moduleName := Name.str `LRISAV (file.path.fileStem.getD "")
      unless env.allImportedModuleNames.contains moduleName do
        throwError "Proof module omitted from audit: {moduleName}"
  for name in roots do
    if (env.find? name).any (·.isAxiom) then throwError "Project axiom: {name}"
  if theorems.isEmpty then throwError "No LRISAV theorems found"
  let (_, dependencies) := ((roots.forM CollectAxioms.collect).run env).run {}
  for axiomName in dependencies.axioms do
    unless allowed.contains axiomName do
      let offending ← roots.findM? fun name => do
        let axioms ← collectAxioms name
        pure (axioms.contains axiomName)
      throwError "{offending} depends on {axiomName}"
  logInfo m!"Checked {roots.length} LRISAV declarations, including {theorems.length} theorems. Only propext, Classical.choice and Quot.sound are allowed."
