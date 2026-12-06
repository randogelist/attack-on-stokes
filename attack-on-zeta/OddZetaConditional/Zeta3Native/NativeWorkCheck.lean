import OddZetaConditional.Zeta3Native.SoftAWorkCheck

/-!
# Assigned-worker check for the nativized receiver and selected import boundary

The imported soft-A gate verifies the sole selected project axiom. This target
also checks the project integer-form receiver, the weaker native denominator
interface, the concrete AHVR adapters, and the absence of the old mixed-provider
and donor declarations from this Lean environment. Execution is restricted to
the assigned native E: worker.
-/

#check IrrationalityOperator.Intermediate.E01_integer_form_soundness
#check Zeta3Native.irrational_of_positive_small_integer_forms
#check Zeta3Native.WeightedKernel.integrable_mul_of_ae_norm_le
#check Zeta3Native.BeukersKernel.exists_norm_bound_on_cube
#check Zeta3Native.BeukersKernel.integrable_continuous_mul_bounded_mul_weight
#check Zeta3Native.BeukersKernel.integrable_continuous_mul_weight
#check Zeta3Native.BeukersKernel.transferRatio_mem_Icc
#check Zeta3Native.BeukersKernel.integrable_continuous_transferRatio_pow_mul_weight
#check Zeta3Beukers.integrableOn_JJ1
#check Zeta3Beukers.integrableOn_JJ2
#check Zeta3Beukers.integrableOn_JJ3
#check Zeta3Native.WeightedKernel.integrable_pow_mul
#check Zeta3Native.WeightedKernel.integral_pow_mul_le
#check Zeta3Native.WeightedKernel.integral_pow_mul_pos
#check Zeta3Native.BeukersKernel.integral_weight
#check Zeta3Native.BeukersKernel.integrable_moment
#check Zeta3Native.BeukersKernel.moment_pos
#check Zeta3Native.BeukersKernel.moment_upper
#check Zeta3Native.NativeReceiver.CofinalDenominatorBound
#check Zeta3Native.NativeReceiver.irrational_of_cofinal_denominator
#check Zeta3Native.NativeReceiver.cofinalDenominatorBound_of_psi_budget
#check Zeta3Native.NativeAHVR.eventualDenominatorBound_of_rawCharacterEstimate
#check Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate
#check Zeta3Native.FiniteArithmetic.log_denominator_eq_psi
#check Zeta3Native.ExplicitEnvelope.abs_sub_le_of_exp_threshold

example {a : ℝ} (ha0 : 0 ≤ a) (ha24 : a < 24)
    (hD : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (Zeta3Native.denominator n : ℝ) ^ 3 ≤ a ^ n) :
    Irrational Zeta3Native.zetaThree :=
  Zeta3Native.NativeReceiver.irrational_of_cofinal_denominator ha0 ha24 hD

example
    (h : AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
      (1 : DirichletCharacter ℂ 1)) :
    Zeta3Native.NativeReceiver.CofinalDenominatorBound (21 : ℝ) :=
  Zeta3Native.NativeAHVR.cofinalTwentyoneDenominatorBound_of_rawCharacterEstimate h

#print axioms IrrationalityOperator.Intermediate.E01_integer_form_soundness
#print axioms Zeta3Native.irrational_of_positive_small_integer_forms
#print axioms Zeta3Native.WeightedKernel.integrable_mul_of_ae_norm_le
#print axioms Zeta3Native.BeukersKernel.exists_norm_bound_on_cube
#print axioms Zeta3Native.BeukersKernel.integrable_continuous_mul_bounded_mul_weight
#print axioms Zeta3Native.BeukersKernel.integrable_continuous_mul_weight
#print axioms Zeta3Native.BeukersKernel.transferRatio_mem_Icc
#print axioms Zeta3Native.BeukersKernel.integrable_continuous_transferRatio_pow_mul_weight
#print axioms Zeta3Beukers.integrableOn_JJ1
#print axioms Zeta3Beukers.integrableOn_JJ2
#print axioms Zeta3Beukers.integrableOn_JJ3
#print axioms Zeta3Native.WeightedKernel.integral_pow_mul_le
#print axioms Zeta3Native.WeightedKernel.integral_pow_mul_pos
#print axioms Zeta3Native.BeukersKernel.integral_weight
#print axioms Zeta3Native.BeukersKernel.moment_pos
#print axioms Zeta3Native.BeukersKernel.moment_upper
#print axioms Zeta3Native.NativeReceiver.irrational_of_cofinal_denominator
#print axioms Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate
#print axioms Zeta3Native.FiniteArithmetic.log_denominator_eq_psi
#print axioms Zeta3Native.ExplicitEnvelope.abs_sub_le_of_exp_threshold

open Lean

run_cmd Elab.Command.liftCoreM do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name :=
    #[``IrrationalityOperator.Intermediate.E01_integer_form_soundness,
      ``Zeta3Native.irrational_of_positive_small_integer_forms,
      ``Zeta3Native.WeightedKernel.integrable_mul_of_ae_norm_le,
      ``Zeta3Native.BeukersKernel.exists_norm_bound_on_cube,
      ``Zeta3Native.BeukersKernel.integrable_continuous_mul_bounded_mul_weight,
      ``Zeta3Native.BeukersKernel.integrable_continuous_mul_weight,
      ``Zeta3Native.BeukersKernel.transferRatio_mem_Icc,
      ``Zeta3Native.BeukersKernel.integrable_continuous_transferRatio_pow_mul_weight,
      ``Zeta3Beukers.integrableOn_JJ1,
      ``Zeta3Beukers.integrableOn_JJ2,
      ``Zeta3Beukers.integrableOn_JJ3,
      ``Zeta3Native.WeightedKernel.integrable_pow_mul,
      ``Zeta3Native.WeightedKernel.integral_pow_mul_le,
      ``Zeta3Native.WeightedKernel.integral_pow_mul_pos,
      ``Zeta3Native.BeukersKernel.integral_weight,
      ``Zeta3Native.BeukersKernel.integrable_moment,
      ``Zeta3Native.BeukersKernel.moment_pos,
      ``Zeta3Native.BeukersKernel.moment_upper,
      ``Zeta3Native.BeukersKernel.lintegral_moment_upper,
      ``Zeta3Native.FiniteArithmetic.log_denominator_eq_psi,
      ``Zeta3Native.ExplicitEnvelope.abs_sub_le_of_exp_threshold,
      ``Zeta3Native.NativeReceiver.irrational_of_cofinally_geometric_integer_forms,
      ``Zeta3Native.NativeReceiver.irrational_of_cofinal_denominator,
      ``Zeta3Native.NativeReceiver.cofinalDenominatorBound_of_psi_budget,
      ``Zeta3Native.NativeReceiver.eventualDenominatorBound_of_eventual_psi_budget,
      ``Zeta3Native.NativeAHVR.eventualDenominatorBound_of_rawCharacterEstimate,
      ``Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate]
  for target in targets do
    let axioms ← collectAxioms target
    let extra := axioms.filter (fun ax => !(standard.contains ax))
    unless extra.isEmpty do
      throwError m!"ZETA3_NATIVE_RECEIVER_UNEXPECTED_AXIOMS {target}: {extra.toList}"
  let excluded : Array Name :=
    #[`Zeta3Native.StrongPNTInput,
      `Zeta3Native.eventually_psi_le_linear_of_literatureHypothesis,
      `Zeta3Native.ProjectInputs.retainedBeukersSource,
      `AttackOnZeta.Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate,
      `LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional,
      `Nat.lcmUpto,
      `Nat.primesLE,
      `Nat.primeCounting,
      `Chebyshev.psi]
  let env ← getEnv
  for name in excluded do
    if env.contains name then
      throwError m!"ZETA3_NATIVE_UNEXPECTED_IMPORTED_DECLARATION {name}"
  logInfo "ZETA3_PROJECT_INTEGER_FORM_RECEIVER_CHECK_COMPLETE"
  logInfo "ZETA3_NATIVE_WEIGHTED_KERNEL_CHECK_COMPLETE"
  logInfo "ZETA3_NATIVE_TRANSFER_INTEGRABILITY_CHECK_COMPLETE"
  logInfo "ZETA3_NATIVE_RECEIVER_NATIVISATION_CHECK_COMPLETE"
  logInfo "ZETA3_FINITE_ARITHMETIC_EXPLICIT_ENVELOPE_CHECK_COMPLETE"
