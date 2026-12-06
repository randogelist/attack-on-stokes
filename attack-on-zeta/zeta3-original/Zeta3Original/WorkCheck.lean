import Zeta3Original.Endpoint
import Lean

/-!
Native worker work check for the original theorem and its exact wrapper.
The command below runs only when this target is compiled on an assigned worker.
A successful work check is not final project certification.
-/

#check zeta_3_irratoinal
#check Zeta3Anchor.ZETA3_RIEMANN_IDENTIFIED
#check Zeta3Original.ORIGINAL_ZETA3_IRRATIONAL
#check Zeta3Original.ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL

#print axioms zeta_3_irratoinal
#print axioms Zeta3Anchor.ZETA3_RIEMANN_IDENTIFIED
#print axioms Zeta3Original.ORIGINAL_ZETA3_IRRATIONAL
#print axioms Zeta3Original.ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL

open Lean

run_cmd Elab.Command.liftCoreM do
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let targets : Array Name :=
    #[``zeta_3_irratoinal,
      ``Zeta3Anchor.ZETA3_RIEMANN_IDENTIFIED,
      ``Zeta3Original.ORIGINAL_ZETA3_IRRATIONAL,
      ``Zeta3Original.ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(allowed.contains ax))
    unless extra.isEmpty do
      throwError m!"UNTRUSTED_AXIOMS {target}: {extra.toList}"
  logInfo "ZETA3_ORIGINAL_AXIOM_CHECK_COMPLETE"
