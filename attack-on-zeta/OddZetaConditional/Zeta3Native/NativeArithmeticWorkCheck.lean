import OddZetaConditional.Zeta3Native.HasseWorkCheck
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Assigned-worker audit of the native arithmetic proof cuts

This target combines the Hasse coefficient, fixed-slice continuity, and finite
LCM divisibility replacements. The old declarations remain available for
compatibility; the audit below checks that they do not occur in the transitive
type/value dependency closure of the concrete Beukers endpoint or its explicit
AHVR receiver.

Keep this file without a `module` header. In Lean 4.33 this imports the full
private declaration data, including theorem bodies. The traversal uses the
checked kernel environment, fails on missing declarations or unexpected axioms,
and visits every declaration at most once across its two roots.

Prepared for execution only on the assigned native E: worker. Source preparation
does not establish that this audit or the candidate proof has passed.
-/

set_option autoImplicit false
noncomputable section

#check Zeta3Beukers.eq1_integrableOn_aux1
#check Zeta3Beukers.eq1_integrableOn_aux2
#check Zeta3Beukers.eq3_integrableOn_aux
#check Zeta3Beukers.J_rr_linear
#check Zeta3Beukers.J_rs_linear
#check Zeta3Native.beukersEndpoints
#check Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate

-- Compatibility declarations may exist; only their use in the selected proof
-- dependency closure is forbidden.
#check Zeta3Beukers.shiftedLegendre_eq_sum
#check Zeta3Beukers.Finsum_iterate_deriv
#check Zeta3Beukers.d_sq'
#check Zeta3Beukers.d_cube'
#check Zeta3Beukers.d_pow

#print axioms Zeta3Beukers.eq1_integrableOn_aux1
#print axioms Zeta3Beukers.eq1_integrableOn_aux2
#print axioms Zeta3Beukers.eq3_integrableOn_aux
#print axioms Zeta3Beukers.J_rr_linear
#print axioms Zeta3Beukers.J_rs_linear
#print axioms Zeta3Native.beukersEndpoints
#print axioms Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate

open Lean

-- The visited set makes the graph traversal finite. Its work is not proof
-- search and may exceed the default elaboration heartbeat budget.
set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``Zeta3Beukers.eq1_integrableOn_aux1,
      ``Zeta3Beukers.eq1_integrableOn_aux2,
      ``Zeta3Beukers.eq3_integrableOn_aux,
      ``Zeta3Beukers.J_rr_linear,
      ``Zeta3Beukers.J_rs_linear,
      ``Zeta3Native.beukersEndpoints,
      ``Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_NATIVE_ARITHMETIC_UNEXPECTED_AXIOMS {target}: {extra.toList}"

  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "ZETA3_NATIVE_ARITHMETIC_REQUIRES_FULL_IMPORT_DATA"
  let kernelEnv := env.toKernelEnv
  let excluded : Array Name :=
    #[``Zeta3Beukers.shiftedLegendre_eq_sum,
      ``Zeta3Beukers.Finsum_iterate_deriv,
      ``Zeta3Beukers.d_sq',
      ``Zeta3Beukers.d_cube',
      ``Zeta3Beukers.d_pow]
  let roots : Array Name :=
    #[``Zeta3Native.beukersEndpoints,
      ``Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate]
  let mut seen : NameSet := {}
  for target in roots do
    let mut todo : Array Name := #[target]
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if !seen.contains name then
        seen := seen.insert name
        if excluded.contains name then
          throwError m!"ZETA3_NATIVE_ARITHMETIC_RETAINED_PROOF_EDGE {target}: {name}"
        let some info := kernelEnv.find? name
          | throwError m!"ZETA3_NATIVE_ARITHMETIC_MISSING_DECLARATION {target}: {name}"
        match info with
        | .axiomInfo _ =>
          unless standard.contains name do
            throwError m!"ZETA3_NATIVE_ARITHMETIC_UNEXPECTED_CLOSURE_AXIOM {target}: {name}"
        | _ => pure ()
        for dependency in info.getUsedConstantsAsSet do
          if !seen.contains dependency then
            todo := todo.push dependency
    logInfo m!"ZETA3_NATIVE_ARITHMETIC_DEPENDENCY_CLOSURE_CHECKED {target}"
  logInfo "ZETA3_NATIVE_ARITHMETIC_CUT_CHECK_COMPLETE"
