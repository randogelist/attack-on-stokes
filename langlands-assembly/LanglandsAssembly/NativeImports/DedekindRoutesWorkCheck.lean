import LanglandsAssembly.NativeImports.DedekindRoutes
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized Dedekind route interface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.ATierGrandRHStructural
open LanglandsAssembly.NativeImports

#check DedekindForwardRoute
#check DedekindRouteConditions
#check DedekindRouteCertificate
#check DEDEKIND_ROUTE_TO_GRAND_RH_PLUS
#check DEDEKIND_ROUTE_CERTIFICATE
#check DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN

#print axioms DEDEKIND_ROUTE_TO_GRAND_RH_PLUS
#print axioms DEDEKIND_ROUTE_CERTIFICATE
#print axioms DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.DEDEKIND_ROUTE_TO_GRAND_RH_PLUS,
      ``LanglandsAssembly.NativeImports.DEDEKIND_ROUTE_CERTIFICATE,
      ``LanglandsAssembly.NativeImports.DEDEKIND_ROUTE_FULL_EQUIVALENCE_CHAIN]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"DEDEKIND_ROUTE_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "DEDEKIND_ROUTE_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"DEDEKIND_ROUTE_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"DEDEKIND_ROUTE_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"DEDEKIND_ROUTE_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "DEDEKIND_ROUTE_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
