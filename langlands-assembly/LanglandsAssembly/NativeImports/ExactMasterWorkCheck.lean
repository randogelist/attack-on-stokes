import LanglandsAssembly.NativeImports.ExactMaster
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized exact PLSI master. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.NativeImports

#check ExactMasterContext
#check ExactMasterBridgePackage
#check ExactMasterFormalProperties
#check EXACT_MASTER_FORMAL_PROPERTIES
#check EXACT_MASTER_GLOBAL_CONSERVATION
#check EXACT_MASTER_FINITE_ARITHMETIC_BOUND
#check EXACT_MASTER_AHVRPNT_EXHAUSTION
#check EXACT_MASTER_GLOBAL_LOCAL_CONSERVATION

#print axioms EXACT_MASTER_FORMAL_PROPERTIES
#print axioms EXACT_MASTER_GLOBAL_CONSERVATION
#print axioms EXACT_MASTER_FINITE_ARITHMETIC_BOUND
#print axioms EXACT_MASTER_AHVRPNT_EXHAUSTION
#print axioms EXACT_MASTER_GLOBAL_LOCAL_CONSERVATION

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.EXACT_MASTER_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.EXACT_MASTER_GLOBAL_CONSERVATION,
      ``LanglandsAssembly.NativeImports.EXACT_MASTER_FINITE_ARITHMETIC_BOUND,
      ``LanglandsAssembly.NativeImports.EXACT_MASTER_AHVRPNT_EXHAUSTION,
      ``LanglandsAssembly.NativeImports.EXACT_MASTER_GLOBAL_LOCAL_CONSERVATION]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"EXACT_MASTER_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "EXACT_MASTER_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
  let kernelEnv := env.toKernelEnv
  let mut seen : NameSet := {}
  for target in targets do
    let mut todo : Array Name := #[target]
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if !seen.contains name then
        seen := seen.insert name
        let some info := kernelEnv.find? name
          | throwError m!"EXACT_MASTER_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"EXACT_MASTER_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"EXACT_MASTER_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "EXACT_MASTER_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
