import OddZetaConditional.Zeta3Native.SharpCofinal
import Lean

/-!
# Assigned-worker check of the explicit sharp-to-cofinal implication

Every producer and bridge checked here must depend only on the three standard
Lean axioms. In particular, the existing standing sharp axiom is not permitted
in the parameterized implication's dependency closure.

Run only on the assigned native E: worker. This is a work check; final
certification remains a separate project-workflow step.
-/

#check LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
#check LanglandsAssembly.AHVRPNTFixedResponseL1.FIXED_RESPONSE_CONTINUOUS
#check LanglandsAssembly.AHVRPNTMovingAbelUniformBase.CORRECTION_PAIR_CONTINUOUS_ON
#check LanglandsAssembly.AHVRPNTMovingAbelUniformBase.COMPLETION_CORRECTION_COMPACT_BOUND
#check LanglandsAssembly.AHVRPNTMovingAbelUniformBase.MOVING_BASE_RESPONSE_L1_BOUND
#check Zeta3Native.SharpCosine.ofReal_cpow_neg_re
#check Zeta3Native.SharpCosine.principal_twistCoeff
#check Zeta3Native.SharpCosine.principal_primeSum_re
#check Zeta3Native.SharpCosine.principal_integral_re_le_weightMass
#check Zeta3Native.MovingWeight.movingExponent_bounds
#check Zeta3Native.MovingWeight.weight_nonneg
#check Zeta3Native.MovingWeight.weight_one
#check Zeta3Native.MovingWeight.weight_antitone
#check Zeta3Native.MovingWeight.weight_le_one
#check Zeta3Native.MovingWeight.weightMass_nonneg
#check Zeta3Native.MovingWeight.rpow_quarter_le_weightMass
#check Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_rpow_quarter
#check Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_movingWeightMass
#check Zeta3Native.MovingWeight.exists_cutoff_gap
#check Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction
#check Zeta3Native.ShrinkingWindow.le_add_div_of_continuousOn_localL1
#check Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower
#check Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower
#check Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper
#check Zeta3Native.SharpCofinal.psi_nat_eq_sum_Icc
#check Zeta3Native.SharpCofinal.principal_correctedReal_eq
#check Zeta3Native.SharpCofinal.weighted_upper_of_correctedLocalL1Bound
#check Zeta3Native.SharpCofinal.cofinal_psi_lt_of_correctedLocalL1Bound
#check Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction
#check Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction
#check Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction
#check Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction

example
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1))
    (c : ℝ) (hc : 1 < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Zeta3Native.FiniteArithmetic.psi (n : ℝ) < c * (n : ℝ) :=
  Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction hSharp c hc N

example
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1)) :
    Zeta3Native.NativeReceiver.CofinalDenominatorBound (21 : ℝ) :=
  Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction hSharp

example
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1)) :
    Irrational Zeta3Native.zetaThree :=
  Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction hSharp

example
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1)) :
    Irrational (riemannZeta (3 : ℂ)).re :=
  Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction hSharp

#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
#print axioms LanglandsAssembly.AHVRPNTFixedResponseL1.FIXED_RESPONSE_CONTINUOUS
#print axioms LanglandsAssembly.AHVRPNTMovingAbelUniformBase.CORRECTION_PAIR_CONTINUOUS_ON
#print axioms LanglandsAssembly.AHVRPNTMovingAbelUniformBase.COMPLETION_CORRECTION_COMPACT_BOUND
#print axioms LanglandsAssembly.AHVRPNTMovingAbelUniformBase.MOVING_BASE_RESPONSE_L1_BOUND
#print axioms Zeta3Native.SharpCosine.ofReal_cpow_neg_re
#print axioms Zeta3Native.SharpCosine.principal_twistCoeff
#print axioms Zeta3Native.SharpCosine.principal_primeSum_re
#print axioms Zeta3Native.SharpCosine.principal_integral_re_le_weightMass
#print axioms Zeta3Native.MovingWeight.movingExponent_bounds
#print axioms Zeta3Native.MovingWeight.weight_nonneg
#print axioms Zeta3Native.MovingWeight.weight_one
#print axioms Zeta3Native.MovingWeight.weight_antitone
#print axioms Zeta3Native.MovingWeight.weight_le_one
#print axioms Zeta3Native.MovingWeight.weightMass_nonneg
#print axioms Zeta3Native.MovingWeight.rpow_quarter_le_weightMass
#print axioms Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_rpow_quarter
#print axioms Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_movingWeightMass
#print axioms Zeta3Native.MovingWeight.exists_cutoff_gap
#print axioms Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction
#print axioms Zeta3Native.ShrinkingWindow.le_add_div_of_continuousOn_localL1
#print axioms Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower
#print axioms Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower
#print axioms Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper
#print axioms Zeta3Native.SharpCofinal.psi_nat_eq_sum_Icc
#print axioms Zeta3Native.SharpCofinal.principal_correctedReal_eq
#print axioms Zeta3Native.SharpCofinal.weighted_upper_of_correctedLocalL1Bound
#print axioms Zeta3Native.SharpCofinal.cofinal_psi_lt_of_correctedLocalL1Bound
#print axioms Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction
#print axioms Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY,
      ``LanglandsAssembly.AHVRPNTFixedResponseL1.FIXED_RESPONSE_CONTINUOUS,
      ``LanglandsAssembly.AHVRPNTMovingAbelUniformBase.CORRECTION_PAIR_CONTINUOUS_ON,
      ``LanglandsAssembly.AHVRPNTMovingAbelUniformBase.COMPLETION_CORRECTION_COMPACT_BOUND,
      ``LanglandsAssembly.AHVRPNTMovingAbelUniformBase.MOVING_BASE_RESPONSE_L1_BOUND,
      ``Zeta3Native.SharpCosine.ofReal_cpow_neg_re,
      ``Zeta3Native.SharpCosine.principal_twistCoeff,
      ``Zeta3Native.SharpCosine.principal_primeSum_re,
      ``Zeta3Native.SharpCosine.principal_integral_re_le_weightMass,
      ``Zeta3Native.MovingWeight.movingExponent_bounds,
      ``Zeta3Native.MovingWeight.weight_nonneg,
      ``Zeta3Native.MovingWeight.weight_one,
      ``Zeta3Native.MovingWeight.weight_antitone,
      ``Zeta3Native.MovingWeight.weight_le_one,
      ``Zeta3Native.MovingWeight.weightMass_nonneg,
      ``Zeta3Native.MovingWeight.rpow_quarter_le_weightMass,
      ``Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_rpow_quarter,
      ``Zeta3Native.MovingWeight.log_sq_div_thirtytwo_le_movingWeightMass,
      ``Zeta3Native.MovingWeight.exists_cutoff_gap,
      ``Zeta3Native.SharpLocalL1.principal_correctedLocalL1Bound_of_sharpReconstruction,
      ``Zeta3Native.ShrinkingWindow.le_add_div_of_continuousOn_localL1,
      ``Zeta3Native.ShrinkingWindow.weighted_cosine_sum_lower,
      ``Zeta3Native.WeightedPrefix.weighted_sum_lower_of_prefix_lower,
      ``Zeta3Native.WeightedPrefix.exists_prefix_lt_of_weighted_upper,
      ``Zeta3Native.SharpCofinal.psi_nat_eq_sum_Icc,
      ``Zeta3Native.SharpCofinal.principal_correctedReal_eq,
      ``Zeta3Native.SharpCofinal.weighted_upper_of_correctedLocalL1Bound,
      ``Zeta3Native.SharpCofinal.cofinal_psi_lt_of_correctedLocalL1Bound,
      ``Zeta3Native.SharpCofinal.cofinal_psi_lt_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.cofinal_twentyone_denominator_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.irrational_zetaThree_of_sharpReconstruction,
      ``Zeta3Native.SharpCofinal.irrational_riemannZeta_three_re_of_sharpReconstruction]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_SHARP_COFINAL_UNEXPECTED_AXIOMS {target}: {extra.toList}"
  let env ← getEnv
  if env.contains `Zeta3Native.SoftA.AHVRPNT then
    throwError "ZETA3_SHARP_COFINAL_IMPORTED_RAW_SOFT_A_AXIOM"
  logInfo "ZETA3_SHARP_COSINE_MOVING_WEIGHT_CHECK_COMPLETE"
  logInfo "ZETA3_SHARP_COFINAL_STANDARD_AXIOMS_CHECK_COMPLETE"
