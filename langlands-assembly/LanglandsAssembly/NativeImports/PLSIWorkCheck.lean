import LanglandsAssembly.NativeImports.PLSI
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized PLSI import surface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.NativeImports

#check GLOBAL_PLSI_IDENTITY_OF_ADAPTER
#check GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION
#check GRAND_RH_PLUS_TO_RAMANUJAN
#check GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION
#check GRAND_RH_PLUS_TO_GLOBAL_LOCAL_PLSI_CONSERVATION
#check GLOBAL_LOCAL_PLSI_IFF_GRAND_RH_AND_RAMANUJAN

#print axioms GLOBAL_PLSI_IDENTITY_OF_ADAPTER
#print axioms GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION
#print axioms GRAND_RH_PLUS_TO_RAMANUJAN
#print axioms GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION
#print axioms GRAND_RH_PLUS_TO_GLOBAL_LOCAL_PLSI_CONSERVATION
#print axioms GLOBAL_LOCAL_PLSI_IFF_GRAND_RH_AND_RAMANUJAN

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.GLOBAL_PLSI_IDENTITY_OF_ADAPTER,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_GLOBAL_PLSI_CONSERVATION,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_RAMANUJAN,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_LOCAL_PLSI_CONSERVATION,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_GLOBAL_LOCAL_PLSI_CONSERVATION,
      ``LanglandsAssembly.NativeImports.GLOBAL_LOCAL_PLSI_IFF_GRAND_RH_AND_RAMANUJAN]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"PLSI_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "PLSI_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"PLSI_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"PLSI_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"PLSI_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "PLSI_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
