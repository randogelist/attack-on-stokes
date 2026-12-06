import LanglandsAssembly.NativeImports.Universal
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized Universal-RH import surface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.ATierGrandRHStructural
open LanglandsAssembly.PotentiallyATierableUniversalClosure
open LanglandsAssembly.NativeImports

#check UniversalFormalProperties
#check UNIVERSAL_GRAND_FORMAL_PROPERTIES
#check DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES
#check GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
#check DEDEKIND_TO_UNIVERSAL_RH_PLUS
#check DEDEKIND_TO_UNIVERSAL_AND_GRAND_RH_PLUS

#print axioms UNIVERSAL_GRAND_FORMAL_PROPERTIES
#print axioms DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES
#print axioms GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
#print axioms DEDEKIND_TO_UNIVERSAL_RH_PLUS
#print axioms DEDEKIND_TO_UNIVERSAL_AND_GRAND_RH_PLUS

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.UNIVERSAL_GRAND_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS,
      ``LanglandsAssembly.NativeImports.DEDEKIND_TO_UNIVERSAL_RH_PLUS,
      ``LanglandsAssembly.NativeImports.DEDEKIND_TO_UNIVERSAL_AND_GRAND_RH_PLUS]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"UNIVERSAL_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "UNIVERSAL_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"UNIVERSAL_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"UNIVERSAL_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"UNIVERSAL_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "UNIVERSAL_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
