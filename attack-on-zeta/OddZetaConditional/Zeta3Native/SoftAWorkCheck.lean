import OddZetaConditional.Zeta3Native.SoftA
import Lean

/-!
# Assigned-worker check: AHVRPNT is the sole project axiom

The Beukers replay and the explicit implication must depend only on standard
Lean axioms. The closed endpoints must use exactly the selected AHVRPNT axiom
in addition to standard axioms. Any legacy Beukers source axiom, another
arithmetic axiom, or `sorryAx` is rejected by these checks.

Run only on the assigned native E: worker. This is a work check, with final
certification governed separately by the project workflow.
-/

#check Zeta3Native.beukersEndpoints
#check Zeta3Native.SoftA.irrational_of_AHVRPNT
#check Zeta3Native.SoftA.AHVRPNT
#check Zeta3Native.SoftA.ZETA3_IRRATIONAL
#check Zeta3Native.SoftA.ZETA3_RIEMANN_REALPART
#check Zeta3Native.SoftA.ZETA3_RIEMANN_NO_RATIONAL

example
    (h : AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
      (1 : DirichletCharacter ℂ 1)) : Irrational Zeta3Native.zetaThree :=
  Zeta3Native.SoftA.irrational_of_AHVRPNT h

example : Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.SoftA.ZETA3_RIEMANN_REALPART

example : ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta (3 : ℂ) :=
  Zeta3Native.SoftA.ZETA3_RIEMANN_NO_RATIONAL

#print axioms Zeta3Native.beukersEndpoints
#print axioms Zeta3Native.SoftA.irrational_of_AHVRPNT
#print axioms Zeta3Native.SoftA.ZETA3_IRRATIONAL
#print axioms Zeta3Native.SoftA.ZETA3_RIEMANN_REALPART
#print axioms Zeta3Native.SoftA.ZETA3_RIEMANN_NO_RATIONAL

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let coreTargets : Array Name :=
    #[``Zeta3Beukers.linear_int,
      ``Zeta3Beukers.JJ_eq_form,
      ``Zeta3Beukers.JJ_pos,
      ``Zeta3Beukers.JJ_upper,
      ``Zeta3Native.beukersEndpoints,
      ``Zeta3Native.SoftA.irrational_of_AHVRPNT]
  for target in coreTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_SOFT_A_UNEXPECTED_CORE_AXIOMS {target}: {extra.toList}"
  let selected := ``Zeta3Native.SoftA.AHVRPNT
  let allowed := standard ++ [selected]
  let closedTargets : Array Name :=
    #[``Zeta3Native.SoftA.ZETA3_IRRATIONAL,
      ``Zeta3Native.SoftA.ZETA3_RIEMANN_REALPART,
      ``Zeta3Native.SoftA.ZETA3_RIEMANN_NO_RATIONAL]
  for target in closedTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(allowed.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_SOFT_A_UNEXPECTED_ENDPOINT_AXIOMS {target}: {extra.toList}"
    unless axioms.contains selected do
      throwError m!"ZETA3_SOFT_A_SELECTED_AHVRPNT_NOT_USED {target}"
  logInfo "ZETA3_SOFT_A_AHVRPNT_ONLY_CHECK_COMPLETE"
