import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Lean.Util.Path
import Frontdoor.WorkCheck
import NativeImports.WorkCheck

open Lean Elab Command

/-! Audit the original FRONTDOOR theorem and its public facade in the local package. -/

run_cmd do
  let packageDir ← liftIO <| IO.FS.realPath (System.FilePath.mk __dir__)
  let localLib ← liftIO <| IO.FS.realPath (packageDir / ".lake" / "build" / "lib" / "lean")
  let toolchainLib ← liftIO do IO.FS.realPath (← Lean.getLibDir (← Lean.getBuildDir))
  let env ← getEnv
  for moduleName in env.allImportedModuleNames do
    let path ← liftIO do IO.FS.realPath (← Lean.findOLean moduleName)
    unless localLib.components.isPrefixOf path.components ||
        toolchainLib.components.isPrefixOf path.components do
      throwError "Module {moduleName} resolved outside the local package and toolchain at {path}"
  for declaration in #[
      ``NumberTheory.Frontdoor.frontdoor_native,
      ``NumberTheory.Frontdoor.frontdoor_of_project_axioms,
      ``NumberTheory.Frontdoor.native_hausdorffMeasure_critical,
      ``NumberTheory.NativeImports.FRONTDOOR,
      ``NumberTheory.NativeImports.FRONTDOOR_CRITICAL_MEASURE] do
    let axioms ← collectAxioms declaration
    for axiomName in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "Unexpected axiom for {declaration}: {axiomName}"
    logInfo "Checked {declaration}: {axioms}"
