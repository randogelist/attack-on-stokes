import OddZetaConditional.NativeImports
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Assigned-worker strict A-Tier audit for the zeta-three package link

The checked roots take an explicit exact provider proof. They must use only the
three standard Lean axioms. In particular, neither closed soft-A input axiom may
occur in the transitive kernel dependency closure.

Keep this file without a `module` header so the worker can inspect full imported
declaration bodies. Run only on the assigned native E: worker.
-/

set_option autoImplicit false
noncomputable section

#check Zeta3Native.ATier.RawProvider
#check Zeta3Native.ATier.SharpProvider
#check Zeta3Native.ATier.Provider
#check Zeta3Native.ATier.irrational_of_rawProvider
#check Zeta3Native.ATier.irrational_of_sharpProvider
#check Zeta3Native.ATier.ZETA3_IRRATIONAL
#check NumberTheory.NativeImports.ZETA3_FROM_RAW
#check NumberTheory.NativeImports.ZETA3_FROM_SHARP
#check NumberTheory.NativeImports.ZETA3_INTERFACE
#check NumberTheory.NativeImports.ZETA3_SPEC
#check NumberTheory.NativeImports.ZETA3
#check NumberTheory.NativeImports.ZETA3_EVIDENCE
#check NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART
#check NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL

example (proof : NumberTheory.NativeImports.Zeta3RawProvider) :
    Irrational NumberTheory.NativeImports.Zeta3Value :=
  NumberTheory.NativeImports.ZETA3_FROM_RAW proof

example (proof : NumberTheory.NativeImports.Zeta3SharpProvider) :
    Irrational NumberTheory.NativeImports.Zeta3Value :=
  NumberTheory.NativeImports.ZETA3_FROM_SHARP proof

example (provider : NumberTheory.NativeImports.Zeta3Provider) :
    Irrational (riemannZeta (3 : ℂ)).re :=
  NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART provider

#print axioms Zeta3Native.ATier.irrational_of_rawProvider
#print axioms Zeta3Native.ATier.irrational_of_sharpProvider
#print axioms Zeta3Native.ATier.ZETA3_IRRATIONAL
#print axioms Zeta3Native.ATier.ZETA3_RIEMANN_REALPART
#print axioms Zeta3Native.ATier.ZETA3_RIEMANN_NO_RATIONAL
#print axioms NumberTheory.NativeImports.ZETA3_FROM_RAW
#print axioms NumberTheory.NativeImports.ZETA3_FROM_SHARP
#print axioms NumberTheory.NativeImports.ZETA3
#print axioms NumberTheory.NativeImports.ZETA3_EVIDENCE
#print axioms NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART
#print axioms NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``Zeta3Native.ATier.irrational_of_rawProvider,
      ``Zeta3Native.ATier.irrational_of_sharpProvider,
      ``Zeta3Native.ATier.ZETA3_IRRATIONAL,
      ``Zeta3Native.ATier.ZETA3_RIEMANN_REALPART,
      ``Zeta3Native.ATier.ZETA3_RIEMANN_NO_RATIONAL,
      ``NumberTheory.NativeImports.ZETA3_FROM_RAW,
      ``NumberTheory.NativeImports.ZETA3_FROM_SHARP,
      ``NumberTheory.NativeImports.ZETA3,
      ``NumberTheory.NativeImports.ZETA3_EVIDENCE,
      ``NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART,
      ``NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_A_TIER_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "ZETA3_A_TIER_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"ZETA3_A_TIER_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"ZETA3_A_TIER_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"ZETA3_A_TIER_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "ZETA3_A_TIER_PROVIDER_INTERFACE_CHECK_COMPLETE"
  logInfo "ZETA3_A_TIER_NATIVE_IMPORT_LINK_CHECK_COMPLETE"
  logInfo "ZETA3_A_TIER_PACKAGE_CHECK_COMPLETE"
