import LanglandsAssembly.NativeImports.Arithmetic
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized arithmetic import surface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.NativeImports

#check ArithmeticBridgePackage
#check ArithmeticFormalProperties
#check arithmeticFormalPropertiesOfGrandRHPlus
#check GRAND_RH_PLUS_TO_ARITHMETIC_GRAND_RH
#check GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND
#check GRAND_RH_PLUS_TO_ALL_AUTOMORPHIC_GRAND_RH
#check ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND

example (F : LanglandsFamily) (P : ArithmeticBridgePackage F)
    (h : GRAND_RH_PLUS F) : FiniteArithmeticBound P.data :=
  GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND F P h

#print axioms arithmeticFormalPropertiesOfGrandRHPlus
#print axioms GRAND_RH_PLUS_TO_ARITHMETIC_GRAND_RH
#print axioms GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND
#print axioms GRAND_RH_PLUS_TO_ALL_AUTOMORPHIC_GRAND_RH
#print axioms ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.arithmeticFormalPropertiesOfGrandRHPlus,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_ARITHMETIC_GRAND_RH,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND,
      ``LanglandsAssembly.NativeImports.GRAND_RH_PLUS_TO_ALL_AUTOMORPHIC_GRAND_RH,
      ``LanglandsAssembly.NativeImports.ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ARITHMETIC_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "ARITHMETIC_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"ARITHMETIC_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"ARITHMETIC_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"ARITHMETIC_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "ARITHMETIC_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
