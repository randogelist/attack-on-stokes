import OddZetaConditional.Zeta3Native.SharpLocalL1
import OddZetaConditional.Zeta3Native.ArithmeticInput
import OddZetaConditional.Zeta3Framework.NativeArithmetic
import OddZetaConditional.Donors.NativeEndpoints
import Lean

/-! Independent bridge check. The joint imports check that raw arithmetic,
the native sharp route, and the legacy donor paths use the same declarations. -/

#check LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
#check AttackOnZeta.Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate
#check Zeta3Native.SharpLocalL1.correctedLocalL1Bound_of_sharpReconstruction
#check Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction

#print axioms Zeta3Native.SharpLocalL1.correctedReal_eq_base_sub_response
#print axioms Zeta3Native.SharpLocalL1.correctedLocalL1Bound_of_sharpReconstruction
#print axioms Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``Zeta3Native.SharpLocalL1.correctedReal_eq_base_sub_response,
      ``Zeta3Native.SharpLocalL1.localL1_sub_le_of_continuous,
      ``Zeta3Native.SharpLocalL1.correctedLocalL1Bound_of_sharpReconstruction,
      ``Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless standard.contains axiomName do
        throwError m!"ZETA3_SHARP_L1_UNEXPECTED_AXIOM {name}: {axiomName}"
  logInfo "ZETA3_SHARP_CORRECTED_L1_BRIDGE_CHECK_COMPLETE"
