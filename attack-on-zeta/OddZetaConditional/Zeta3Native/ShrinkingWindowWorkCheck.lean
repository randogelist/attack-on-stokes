import OddZetaConditional.Zeta3Native.ShrinkingWindow
import Lean

/-! Independent compact-window averaging and finite cosine check. -/

#check Zeta3Native.ShrinkingWindow.le_add_div_of_localL1
#check Zeta3Native.ShrinkingWindow.le_add_div_of_continuousOn_localL1
#check Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower

#print axioms Zeta3Native.ShrinkingWindow.le_add_div_of_localL1
#print axioms Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``Zeta3Native.ShrinkingWindow.le_add_div_of_localL1,
      ``Zeta3Native.ShrinkingWindow.le_add_div_of_continuousOn_localL1,
      ``Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless standard.contains axiomName do
        throwError m!"ZETA3_SHRINKING_WINDOW_UNEXPECTED_AXIOM {name}: {axiomName}"
  logInfo "ZETA3_SHRINKING_WINDOW_CHECK_COMPLETE"
