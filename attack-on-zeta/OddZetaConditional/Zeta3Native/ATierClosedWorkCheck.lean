import OddZetaConditional.NativeImports.Zeta3ATier
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Closed zeta-three A-Tier audit

This audit checks the exact no-argument theorem and the theorem-backed
StrongPNT provider.  Every inspected declaration must use only Lean's three
standard foundational axioms.  Any project axiom or `sorryAx` is rejected.

Keep this file without a `module` header so the assigned native worker can
inspect complete imported declaration bodies.
-/

set_option autoImplicit false
noncomputable section

#check StrongPNT
#check Zeta3Native.ATierClosed.strongPNTInput
#check Zeta3Native.ATierClosed.ZETA3_A_TIER
#check Zeta3Native.ATierClosed.ZETA3_RIEMANN_REALPART_A_TIER
#check Zeta3Native.ATierClosed.ZETA3_RIEMANN_NO_RATIONAL_A_TIER
#check NumberTheory.NativeImports.ZETA3_A_TIER
#check NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART_A_TIER
#check NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL_A_TIER

example : Irrational NumberTheory.NativeImports.Zeta3Value :=
  NumberTheory.NativeImports.ZETA3_A_TIER

example : Irrational (riemannZeta (3 : ℂ)).re :=
  NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART_A_TIER

#print axioms StrongPNT
#print axioms Zeta3Native.ATierClosed.strongPNTInput
#print axioms Zeta3Native.ATierClosed.ZETA3_A_TIER
#print axioms Zeta3Native.ATierClosed.ZETA3_RIEMANN_REALPART_A_TIER
#print axioms Zeta3Native.ATierClosed.ZETA3_RIEMANN_NO_RATIONAL_A_TIER
#print axioms NumberTheory.NativeImports.ZETA3_A_TIER
#print axioms NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART_A_TIER
#print axioms NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL_A_TIER

open Lean

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``StrongPNT,
      ``Zeta3Native.ATierClosed.strongPNTInput,
      ``Zeta3Native.ATierClosed.ZETA3_A_TIER,
      ``Zeta3Native.ATierClosed.ZETA3_RIEMANN_REALPART_A_TIER,
      ``Zeta3Native.ATierClosed.ZETA3_RIEMANN_NO_RATIONAL_A_TIER,
      ``NumberTheory.NativeImports.ZETA3_A_TIER,
      ``NumberTheory.NativeImports.ZETA3_RIEMANN_REALPART_A_TIER,
      ``NumberTheory.NativeImports.ZETA3_RIEMANN_NO_RATIONAL_A_TIER]

  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_CLOSED_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "ZETA3_CLOSED_REQUIRES_FULL_IMPORT_DATA"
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
          | throwError m!"ZETA3_CLOSED_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"ZETA3_CLOSED_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"ZETA3_CLOSED_DEPENDENCY_CLOSURE_CHECKED {target}"

  logInfo "ZETA3_CLOSED_STRONGPNT_PROVIDER_CHECK_COMPLETE"
  logInfo "ZETA3_CLOSED_UNCONDITIONAL_THEOREM_CHECK_COMPLETE"
  logInfo "ZETA3_A_TIER_CANDIDATE_CHECK_COMPLETE"
