import LanglandsAssembly.NativeImports.GrandRH
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized Grand-RH import surface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.ATierGrandRHStructural
open LanglandsAssembly.PotentiallyATierableGrandRHClosure
open LanglandsAssembly.NativeImports

#check GrandRHFormalProperties
#check GRAND_RH_FORMAL_PROPERTIES
#check DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES
#check DEDEKIND_TO_GRAND_RH_PLUS
#check GRAND_RH_PLUS_TO_ALL_SLOPE_QQRH
#check GRAND_RH_PLUS_TO_CAYLEY_ZERO_LOSS

example (A : IdentityPackage) {F : LanglandsFamily}
    (h : GRAND_RH_PLUS F) : FamilyAllSlopeQQRH F :=
  GRAND_RH_PLUS_TO_ALL_SLOPE_QQRH A h

#print axioms GRAND_RH_FORMAL_PROPERTIES
#print axioms DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES
#print axioms DEDEKIND_TO_GRAND_RH_PLUS
#print axioms GRAND_RH_PLUS_TO_ALL_SLOPE_QQRH
#print axioms GRAND_RH_PLUS_TO_CAYLEY_ZERO_LOSS

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.GRAND_RH_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES,
      ``LanglandsAssembly.NativeImports.DEDEKIND_TO_GRAND_RH_PLUS,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_ALL_SLOPE_QQRH,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_CAYLEY_ZERO_LOSS]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"GRAND_RH_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "GRAND_RH_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"GRAND_RH_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"GRAND_RH_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"GRAND_RH_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "GRAND_RH_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
