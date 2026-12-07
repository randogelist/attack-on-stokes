import Lean.Data.Json
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.Path
import GGH
import BTierLeanTreeMirror
import BTierLeanTreeMirror.MMSM.FiniteTraceCheck
import BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.ENNRealCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.SetCompatibility
import BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuity
import BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuityReceiver
import BTierLeanTreeMirror.NativeImports.SmallIdentities.CappedTightness
import BTierLeanTreeMirror.NativeImports.SmallIdentities.FiniteSum
import BTierLeanTreeMirror.NativeImports.SmallIdentities.LeafCompatibility
import BTierLeanTreeMirror.NativeImports.SmallIdentities.PredicateLeaf
import BTierLeanTreeMirror.NativeImports.SmallIdentities.ScalarOrder

/-! Check the compiled imports of the public aggregate and individually addressable modules. -/

open Lean Elab Command

private def readInventory (text : String) : Except String (Std.HashMap String (Array String)) := do
  let manifest ← Json.parse text
  let rows ← (← manifest.getObjVal? "modules").getArr?
  let mut modules : Std.HashMap String (Array String) := {}
  for row in rows do
    let name ← (← row.getObjVal? "module").getStr?
    let imports ← (← (← row.getObjVal? "imports").getArr?).mapM Json.getStr?
    if modules.contains name then
      throw s!"Duplicate inventory entry for {name}"
    modules := modules.insert name imports
  pure modules

private def checkEdges (name : String) (expected : Array String) (imports : Array Import) :
    CommandElabM Unit := do
  let actual := imports.map fun entry => entry.module.toString
  let missing := expected.filter fun dep => !actual.contains dep
  let extra := actual.filter fun dep => !expected.contains dep
  unless missing.isEmpty && extra.isEmpty do
    let missingNames := String.intercalate ", " missing.toList
    let extraNames := String.intercalate ", " extra.toList
    throwError "Imports differ for {name}. Missing [{missingNames}]. Extra [{extraNames}]."

private def checkCompiledImports : CommandElabM Unit := do
  let sourceDir ← liftIO <| IO.FS.realPath (System.FilePath.mk __dir__)
  let some packageDir := sourceDir.parent | throwError "Cannot locate the B-Tier package directory"
  let inventory ← liftIO <| IO.FS.readFile (packageDir / "LOCAL_IMPORT_CLOSURE.json")
  let mut expected ← match readInventory inventory with
    | .ok entries => pure entries
    | .error message => throwError "Invalid B-Tier import inventory: {message}"
  let localLib ← liftIO <| IO.FS.realPath (packageDir / ".lake" / "build" / "lib" / "lean")
  let toolchainLib ← liftIO do IO.FS.realPath (← Lean.getLibDir (← Lean.getBuildDir))
  let env ← getEnv
  let root := env.header.mainModule.toString
  let some rootImports := expected[root]? | throwError "Missing inventory entry for {root}"
  checkEdges root rootImports env.header.imports
  expected := expected.erase root
  let mut localCount := 0
  let mut toolchainCount := 0
  unless env.allImportedModuleNames.size == env.header.moduleData.size do
    throwError "The compiler did not provide metadata for every loaded module"
  for (name, data) in env.allImportedModuleNames.zip env.header.moduleData do
    let path ← liftIO do IO.FS.realPath (← Lean.findOLean name)
    let key := name.toString
    if localLib.components.isPrefixOf path.components then
      let some imports := expected[key]? | throwError "Unrecorded local module {key}"
      checkEdges key imports data.imports
      expected := expected.erase key
      localCount := localCount + 1
    else if toolchainLib.components.isPrefixOf path.components then
      toolchainCount := toolchainCount + 1
    else
      throwError "Module {key} resolves outside the package and pinned toolchain at {path}"
  unless expected.isEmpty do
    let missingNames := String.intercalate ", " expected.keys
    throwError "Inventory includes modules absent from the compiled closure: {missingNames}"
  logInfo "Checked {localCount} compiled local modules and {toolchainCount} pinned toolchain modules"

run_cmd checkCompiledImports
