import OddZetaConditional.Zeta3Native.WeightedPrefix
import Lean

/-! Independent finite weighted-prefix arithmetic check. -/

#check Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower
#check Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper

#print axioms Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower
#print axioms Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower,
      ``Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless standard.contains axiomName do
        throwError m!"ZETA3_WEIGHTED_PREFIX_UNEXPECTED_AXIOM {name}: {axiomName}"
  logInfo "ZETA3_WEIGHTED_PREFIX_CERTIFICATE_CHECK_COMPLETE"
