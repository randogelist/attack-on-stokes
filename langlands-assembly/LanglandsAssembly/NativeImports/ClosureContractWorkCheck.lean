import LanglandsAssembly.NativeImports.ClosureContract
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized closure contract. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.NativeImports

#check InvestigationPackage
#check InvestigationPackage.ofConditions
#check INVESTIGATION_PACKAGE_FORMAL_PROPERTIES
#check INVESTIGATION_PACKAGE_TO_UNIVERSAL_RH_PLUS
#check INVESTIGATION_PACKAGE_TO_GRAND_RH_PLUS
#check INVESTIGATION_PACKAGE_TO_ALL_SLOPE_QQRH
#check INVESTIGATION_PACKAGE_TO_UNIVERSAL_CAYLEY_ZERO_LOSS

#print axioms INVESTIGATION_PACKAGE_FORMAL_PROPERTIES
#print axioms INVESTIGATION_PACKAGE_TO_UNIVERSAL_RH_PLUS
#print axioms INVESTIGATION_PACKAGE_TO_GRAND_RH_PLUS
#print axioms INVESTIGATION_PACKAGE_TO_ALL_SLOPE_QQRH
#print axioms INVESTIGATION_PACKAGE_TO_UNIVERSAL_CAYLEY_ZERO_LOSS

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.INVESTIGATION_PACKAGE_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.INVESTIGATION_PACKAGE_TO_UNIVERSAL_RH_PLUS,
      ``LanglandsAssembly.NativeImports.INVESTIGATION_PACKAGE_TO_GRAND_RH_PLUS,
      ``LanglandsAssembly.NativeImports.INVESTIGATION_PACKAGE_TO_ALL_SLOPE_QQRH,
      ``LanglandsAssembly.NativeImports.INVESTIGATION_PACKAGE_TO_UNIVERSAL_CAYLEY_ZERO_LOSS]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"CLOSURE_CONTRACT_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "CLOSURE_CONTRACT_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"CLOSURE_CONTRACT_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"CLOSURE_CONTRACT_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"CLOSURE_CONTRACT_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "CLOSURE_CONTRACT_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
