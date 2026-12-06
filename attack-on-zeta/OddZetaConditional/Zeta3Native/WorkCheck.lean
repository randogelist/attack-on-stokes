import OddZetaConditional.Zeta3Native.ProjectInputs
import Lean

/-!
# Assigned-worker check of the native zeta-three assembly

This target checks exact endpoint types and separates standard-only bridge
proofs from the deliberately axiomatic Stage 1 source cuts. Execute only on
the assigned native E: worker. Its work result is not final certification.
-/

#check Zeta3Native.riemannZeta_three_eq
#check Zeta3Native.log_lcmUpto_eq_psi
#check Zeta3Native.principal_psiError_eq
#check Zeta3Native.principalSquareRootBound_of_rawCharacterEstimate
#check Zeta3Native.denominatorBound_of_strongPNT
#check Zeta3Native.denominatorBound_of_principalAHVR
#check Zeta3Native.clearedForm_eventually_geometric
#check Zeta3Native.irrational_of_beukers_and_strongPNT
#check Zeta3Native.irrational_of_beukers_and_principalAHVR

example (hB : Zeta3Native.RetainedBeukersEndpoints)
    (hPNT : Zeta3Native.StrongPNTInput) : Irrational Zeta3Native.zetaThree :=
  Zeta3Native.irrational_of_beukers_and_strongPNT hB hPNT

example (hB : Zeta3Native.RetainedBeukersEndpoints)
    (hAHVR : Zeta3Native.PrincipalSquareRootBound) :
    Irrational Zeta3Native.zetaThree :=
  Zeta3Native.irrational_of_beukers_and_principalAHVR hB hAHVR

example : Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_RIEMANN_REALPART

#print axioms Zeta3Native.irrational_of_beukers_and_strongPNT
#print axioms Zeta3Native.irrational_of_beukers_and_principalAHVR
#print axioms Zeta3Native.principalSquareRootBound_of_rawCharacterEstimate
#print axioms Zeta3Native.ProjectInputs.ZETA3_NATIVE_STRONGPNT_FORMAL_CLOSURE
#print axioms Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_FORMAL_CLOSURE
#print axioms Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_RIEMANN_NO_RATIONAL

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let coreTargets : Array Name :=
    #[``Zeta3Native.riemannZeta_three_eq,
      ``Zeta3Native.log_lcmUpto_eq_psi,
      ``Zeta3Native.principal_psiError_eq,
      ``Zeta3Native.principalSquareRootBound_of_rawCharacterEstimate,
      ``Zeta3Native.denominatorBound_of_strongPNT,
      ``Zeta3Native.denominatorBound_of_principalAHVR,
      ``Zeta3Native.clearedForm_eventually_geometric,
      ``Zeta3Native.irrational_of_positive_small_integer_forms,
      ``Zeta3Native.irrational_of_beukers_and_strongPNT,
      ``Zeta3Native.irrational_of_beukers_and_principalAHVR]
  for target in coreTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_NATIVE_UNEXPECTED_CORE_AXIOMS {target}: {extra.toList}"
  let strongAllowed := standard ++
    [``Zeta3Native.ProjectInputs.retainedBeukersSource,
      ``Zeta3Native.ProjectInputs.strongPNTSource]
  let strongAxioms ← collectAxioms
    ``Zeta3Native.ProjectInputs.ZETA3_NATIVE_STRONGPNT_FORMAL_CLOSURE
  let strongExtra := strongAxioms.filter (fun ax => !(strongAllowed.contains ax))
  unless strongExtra.isEmpty do
    throwError m!"ZETA3_NATIVE_UNEXPECTED_STRONGPNT_AXIOMS: {strongExtra.toList}"
  let ahvrAllowed := standard ++
    [``Zeta3Native.ProjectInputs.retainedBeukersSource,
      ``AttackOnZeta.Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate]
  let ahvrTargets : Array Name :=
    #[``Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_FORMAL_CLOSURE,
      ``Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_RIEMANN_REALPART,
      ``Zeta3Native.ProjectInputs.ZETA3_NATIVE_AHVR_RIEMANN_NO_RATIONAL]
  for target in ahvrTargets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(ahvrAllowed.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_NATIVE_UNEXPECTED_AHVR_AXIOMS {target}: {extra.toList}"
  logInfo "ZETA3_NATIVE_CORE_AND_SOURCE_CUT_CHECK_COMPLETE"
