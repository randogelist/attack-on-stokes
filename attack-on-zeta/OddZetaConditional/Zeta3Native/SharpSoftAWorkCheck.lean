import OddZetaConditional.Zeta3Native.SharpSoftA
import OddZetaConditional.Zeta3Native.SharpCofinalWorkCheck
import OddZetaConditional.Zeta3Native.SharpLocalL1WorkCheck
import OddZetaConditional.Zeta3Native.WeightedPrefixWorkCheck
import OddZetaConditional.Zeta3Native.ShrinkingWindowWorkCheck
import Lean

/-!
# Assigned-worker gate for the existing sharp soft-A axiom

The explicit implications must use only standard Lean axioms. The closed
irrationality endpoints must use exactly those three axioms and the existing
project sharp-reconstruction axiom. Any raw soft-A input, other project axiom,
or sorryAx is rejected.

This target also imports the independent producer, local-L1, finite-prefix,
and shrinking-window gates so the complete sharp route is checked together.

Run only on the assigned native E: worker. A successful work check does not
by itself constitute final certification.
-/

#check DirichletCharacter.isPrimitive_one_level_one
#check LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
#check Zeta3Native.SharpSoftA.principal_sharpReconstruction
#check Zeta3Native.SharpSoftA.ZETA3_IRRATIONAL
#check Zeta3Native.SharpSoftA.ZETA3_RIEMANN_REALPART
#check Zeta3Native.SharpSoftA.ZETA3_RIEMANN_NO_RATIONAL

example : Irrational Zeta3Native.zetaThree :=
  Zeta3Native.SharpSoftA.ZETA3_IRRATIONAL

example : Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.SharpSoftA.ZETA3_RIEMANN_REALPART

example : ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) :=
  Zeta3Native.SharpSoftA.ZETA3_RIEMANN_NO_RATIONAL

#print axioms Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction
#print axioms Zeta3Native.SharpSoftA.principal_sharpReconstruction
#print axioms Zeta3Native.SharpSoftA.ZETA3_IRRATIONAL
#print axioms Zeta3Native.SharpSoftA.ZETA3_RIEMANN_REALPART
#print axioms Zeta3Native.SharpSoftA.ZETA3_RIEMANN_NO_RATIONAL

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let coreTargets : Array Name :=
    #[``Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction]
  for target in coreTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_SHARP_SOFT_A_UNEXPECTED_CORE_AXIOMS {target}: {extra.toList}"
  let selected := ``LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
  let allowed := standard ++ [selected]
  let hAxioms ← collectAxioms ``Zeta3Native.SharpSoftA.principal_sharpReconstruction
  let hExtra := hAxioms.filter (fun ax => !(allowed.contains ax))
  unless hExtra.isEmpty do
    throwError m!"ZETA3_SHARP_SOFT_A_UNEXPECTED_PRINCIPAL_AXIOMS {hExtra.toList}"
  unless hAxioms.contains selected do
    throwError "ZETA3_SHARP_SOFT_A_SELECTED_AXIOM_NOT_USED_FOR_PRINCIPAL"
  let closedTargets : Array Name :=
    #[``Zeta3Native.SharpSoftA.ZETA3_IRRATIONAL,
      ``Zeta3Native.SharpSoftA.ZETA3_RIEMANN_REALPART,
      ``Zeta3Native.SharpSoftA.ZETA3_RIEMANN_NO_RATIONAL]
  for target in closedTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(allowed.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_SHARP_SOFT_A_UNEXPECTED_ENDPOINT_AXIOMS {target}: {extra.toList}"
    for expected in allowed do
      unless axioms.contains expected do
        throwError m!"ZETA3_SHARP_SOFT_A_MISSING_EXPECTED_AXIOM {target}: {expected}"
  let env ← getEnv
  if env.contains `Zeta3Native.SoftA.AHVRPNT then
    throwError "ZETA3_SHARP_SOFT_A_IMPORTED_RAW_SOFT_A_AXIOM"
  if env.contains `LanglandsAssembly.AHVRPNTOnlyGRHCore.AHVRPNT_CHARACTER_TO_RIGHT_ZERO_EXCLUSION then
    throwError "ZETA3_SHARP_IMPORTED_INCIDENTAL_GRH_CORE"
  logInfo "ZETA3_SHARP_COMPACT_PROVIDER_BOUNDARY_CHECK_COMPLETE"
  logInfo "ZETA3_SHARP_SOFT_A_EXISTING_AHVRPNT_ONLY_CHECK_COMPLETE"
  logInfo "ZETA3_SHARP_FULL_ROUTE_CHECK_COMPLETE"
