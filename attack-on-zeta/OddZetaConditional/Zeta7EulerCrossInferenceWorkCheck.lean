import OddZetaConditional.Zeta7EulerCrossInference
import Lean

/-!
# Opt-in work check for the elementary Euler cross-inference module

PREPARED_SOURCE: this file is a future assigned-worker check, not an execution
record. No native result, arithmetic admission, or final certification is
recorded by its presence. Run only on an explicitly assigned native E: worker.

The new receiver retains its cofinal integer budget as an argument. The LCM
adapters retain their arithmetic estimates as arguments. The transitive
dependency check therefore permits only the standard foundational axioms.
-/

#check AttackOnZeta.Zeta7EulerCrossInference.lastCoordinate_normalized
#check AttackOnZeta.Zeta7EulerCrossInference.gramEnergy_lastCoordinate
#check AttackOnZeta.Zeta7EulerCrossInference.rootError_le_shifted_eulerError
#check AttackOnZeta.Zeta7EulerCrossInference.rootError_positive_and_le_coordinateEnvelope
#check AttackOnZeta.Zeta7EulerCrossInference.eulerLower_le_hankelRoot
#check AttackOnZeta.Zeta7EulerCrossInference.coordinateCheck_iff_real
#check AttackOnZeta.Zeta7EulerCrossInference.coordinateCheck_excludes_bounded_denominators
#check AttackOnZeta.Zeta7EulerCrossInference.irrational_of_coordinate_budget
#check AttackOnZeta.Zeta7EulerCrossInference.quadraticTrial_one
#check AttackOnZeta.Zeta7EulerCrossInference.cubicNumerator_upper_identity
#check AttackOnZeta.Zeta7EulerCrossInference.cubicNumerator_lower_identity
#check AttackOnZeta.Zeta7EulerCrossInference.abs_weighted_quadraticTrial_le
#check AttackOnZeta.Zeta7EulerCrossInference.weighted_quadraticTrial_sq_le
#check AttackOnZeta.Zeta7EulerCrossInference.lcmUpto_seventh_le_pow_of_psi_budget
#check AttackOnZeta.Zeta7EulerCrossInference.log_lcmUpto_seventh_sub_eq
#check AttackOnZeta.Zeta7EulerCrossInference.abs_log_lcmUpto_seventh_sub_le
#check AttackOnZeta.Zeta7EulerCrossInference.eventually_lcmUpto_seventh_le_pow_of_rawCharacterEstimate

#print axioms AttackOnZeta.Zeta7EulerCrossInference.rootError_positive_and_le_coordinateEnvelope
#print axioms AttackOnZeta.Zeta7EulerCrossInference.irrational_of_coordinate_budget
#print axioms AttackOnZeta.Zeta7EulerCrossInference.weighted_quadraticTrial_sq_le
#print axioms AttackOnZeta.Zeta7EulerCrossInference.abs_log_lcmUpto_seventh_sub_le
#print axioms AttackOnZeta.Zeta7EulerCrossInference.eventually_lcmUpto_seventh_le_pow_of_rawCharacterEstimate

open Lean

run_cmd Elab.Command.liftCoreM do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``AttackOnZeta.Zeta7EulerCrossInference.lastCoordinate_normalized,
      ``AttackOnZeta.Zeta7EulerCrossInference.gramEnergy_lastCoordinate,
      ``AttackOnZeta.Zeta7EulerCrossInference.rootError_le_shifted_eulerError,
      ``AttackOnZeta.Zeta7EulerCrossInference.rootError_positive_and_le_coordinateEnvelope,
      ``AttackOnZeta.Zeta7EulerCrossInference.eulerLower_le_hankelRoot,
      ``AttackOnZeta.Zeta7EulerCrossInference.coordinateCheck_iff_real,
      ``AttackOnZeta.Zeta7EulerCrossInference.coordinateCheck_excludes_bounded_denominators,
      ``AttackOnZeta.Zeta7EulerCrossInference.irrational_of_coordinate_budget,
      ``AttackOnZeta.Zeta7EulerCrossInference.quadraticTrial_one,
      ``AttackOnZeta.Zeta7EulerCrossInference.cubicNumerator_upper_identity,
      ``AttackOnZeta.Zeta7EulerCrossInference.cubicNumerator_lower_identity,
      ``AttackOnZeta.Zeta7EulerCrossInference.abs_weighted_quadraticTrial_le,
      ``AttackOnZeta.Zeta7EulerCrossInference.weighted_quadraticTrial_sq_le,
      ``AttackOnZeta.Zeta7EulerCrossInference.lcmUpto_seventh_le_pow_of_psi_budget,
      ``AttackOnZeta.Zeta7EulerCrossInference.log_lcmUpto_seventh_sub_eq,
      ``AttackOnZeta.Zeta7EulerCrossInference.abs_log_lcmUpto_seventh_sub_le,
      ``AttackOnZeta.Zeta7EulerCrossInference.eventually_lcmUpto_seventh_le_pow_of_rawCharacterEstimate]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(allowed.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA7_EULER_CROSS_INFERENCE_UNEXPECTED_AXIOMS {target}: {extra.toList}"
  logInfo "ZETA7_EULER_CROSS_INFERENCE_WORK_CHECK_COMPLETE"
