import LanglandsAssembly.NativeImports.DirichletGRH
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Native audit for the strict parameterized Dirichlet-GRH interface. -/

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open LanglandsAssembly.NativeImports

#check DirichletIdentityPackage
#check DIRICHLET_GRH_CLOSURE_ATLAS
#check RH_IFF_PRIMITIVE_DIRICHLET_GRH
#check RH_IFF_TEXTBOOK_DIRICHLET_GRH
#check RH_IFF_FINITE_DIRICHLET_FACTORIZATION_GRH
#check GENERALIZED_CAYLEY_LIFT_OF_FOUR_FACTORS
#check GENERALIZED_CAYLEY_LIFT_OF_HVR_PROPAGATION

#print axioms DIRICHLET_GRH_CLOSURE_ATLAS
#print axioms RH_IFF_PRIMITIVE_DIRICHLET_GRH
#print axioms RH_IFF_TEXTBOOK_DIRICHLET_GRH
#print axioms RH_IFF_FINITE_DIRICHLET_FACTORIZATION_GRH
#print axioms GENERALIZED_CAYLEY_LIFT_OF_FOUR_FACTORS
#print axioms GENERALIZED_CAYLEY_LIFT_OF_HVR_PROPAGATION

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.NativeImports.DIRICHLET_GRH_CLOSURE_ATLAS,
      ``LanglandsAssembly.NativeImports.RH_IFF_PRIMITIVE_DIRICHLET_GRH,
      ``LanglandsAssembly.NativeImports.RH_IFF_TEXTBOOK_DIRICHLET_GRH,
      ``LanglandsAssembly.NativeImports.RH_IFF_FINITE_DIRICHLET_FACTORIZATION_GRH,
      ``LanglandsAssembly.NativeImports.GENERALIZED_CAYLEY_LIFT_OF_FOUR_FACTORS,
      ``LanglandsAssembly.NativeImports.GENERALIZED_CAYLEY_LIFT_OF_HVR_PROPAGATION]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"DIRICHLET_GRH_NATIVE_IMPORT_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "DIRICHLET_GRH_NATIVE_IMPORT_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"DIRICHLET_GRH_NATIVE_IMPORT_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"DIRICHLET_GRH_NATIVE_IMPORT_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"DIRICHLET_GRH_NATIVE_IMPORT_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "DIRICHLET_GRH_NATIVE_IMPORT_PARAMETERIZED_INTERFACE_CHECK_COMPLETE"
