import LanglandsAssembly.GrandRHArithmeticSkeleton
import LanglandsAssembly.GrandRHAxiomTransport
import LanglandsAssembly.GrandRHFourierClosure
import LanglandsAssembly.GrandRHNativeCircle
import LanglandsAssembly.GrandRHNativeDensity
import LanglandsAssembly.GrandRHNativeAAUR
import LanglandsAssembly.GrandRHPrimeTail
import LanglandsAssembly.GrandRHCayleyGeometry
import LanglandsAssembly.GrandRHTaylorObstruction
import LanglandsAssembly.GrandRHLaguerreEnvelope
import LanglandsAssembly.GrandRHPoleRegularization
import LanglandsAssembly.GrandRHNativeAnalyticClosure
import LanglandsAssembly.GrandRHTaylorEquivalence
import LanglandsAssembly.GrandRHCompletedEquivalence
import LanglandsAssembly.GrandRHEulerTaylorExchange
import LanglandsAssembly.GrandRHLaguerreGenerating
import LanglandsAssembly.GrandRHPrincipalZeta

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.GrandRHArithmeticSkeleton

-- Type checks for the exact conditional receiving roots; no premise is supplied here.
example (A : AutomorphicData) (E : ForwardConditions A) :
    FiniteArithmeticBound A → GRAND_RH A :=
  GRAND_RH_CONDITIONAL_FORMAL_CLOSURE A E

example (A : AutomorphicData) (E : EquivalenceConditions A) :
    GRAND_RH A ↔ FiniteArithmeticBound A :=
  GRAND_RH_iff_finiteArithmeticBound A E

example (A : AutomorphicData) (U : AutomorphicUniverse)
    (C : ExactAutomorphicCoverage A U) (E : ForwardConditions A) :
    FiniteArithmeticBound A → GRAND_RH_on U :=
  GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL A U C E

#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_iff_rightZeroFree
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.subexponential_transfer
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.boundedDifference_of_exponentialTail
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_iff_finiteArithmeticBound
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.offCriticalZero_obstructs_finiteArithmeticBound
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_ARITHMETIC_ATLAS
#print axioms LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL

end LanglandsAssembly.GrandRHArithmeticSkeleton

namespace LanglandsAssembly.GrandRHAxiomTransport

open GrandRHArithmeticSkeleton

example (c : ℕ → ℂ) : PositivePairs c ↔ Subexponential c :=
  positivePairs_iff_subexponential c

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obstruction : TaylorObstruction A) :
    AutomorphicHVRTransfer A registeredHVR → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_REGISTERED_HVR A C U E tail obstruction

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (G : CompletedPLSIData C) :
    AHVRPNTHeightOneLift registeredAHVRPNT G → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_REGISTERED_AHVRPNT A C U E G

#print axioms LanglandsAssembly.GrandRHAxiomTransport.positivePairs_iff_subexponential
#print axioms LanglandsAssembly.GrandRHAxiomTransport.pairPositive_of_toeplitzPositiveAt
#print axioms LanglandsAssembly.GrandRHAxiomTransport.subexponential_of_hvrTransfer
#print axioms LanglandsAssembly.GrandRHAxiomTransport.positivePairs_of_circleMoments
#print axioms LanglandsAssembly.GrandRHAxiomTransport.positivePairs_at_of_unitaryOrbit
#print axioms LanglandsAssembly.GrandRHAxiomTransport.GRAND_RH_FROM_REGISTERED_HVR
#print axioms LanglandsAssembly.GrandRHAxiomTransport.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR
#print axioms LanglandsAssembly.GrandRHAxiomTransport.criticalLine_of_heightOne_match
#print axioms LanglandsAssembly.GrandRHAxiomTransport.heightOne_match_of_ahvrpnt
#print axioms LanglandsAssembly.GrandRHAxiomTransport.plsiConservation_of_ahvrpnt
#print axioms LanglandsAssembly.GrandRHAxiomTransport.GRAND_RH_COMPLETED_FROM_REGISTERED_AHVRPNT
#print axioms LanglandsAssembly.GrandRHAxiomTransport.REGISTERED_PRINCIPAL_ANCHOR

end LanglandsAssembly.GrandRHAxiomTransport

namespace LanglandsAssembly.GrandRHFourierClosure

open GrandRHArithmeticSkeleton GrandRHAxiomTransport

example (c : ℕ → ℂ) : PositiveToeplitz c ↔ WeightedL1 c :=
  positiveToeplitz_iff_weightedL1 c

example (V : HVRBernsteinGrowth) (c : ℕ → ℂ) : HVRTransfer V c ↔ WeightedL1 c :=
  hvrTransfer_iff_weightedL1 V c

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obs : TaylorObstruction A) :
    AutomorphicWeightedL1 A → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L1 A C U E tail obs

#print axioms LanglandsAssembly.GrandRHFourierClosure.weightedL1_iff_subexponential
#print axioms LanglandsAssembly.GrandRHFourierClosure.gapRow_le
#print axioms LanglandsAssembly.GrandRHFourierClosure.gapColumn_le
#print axioms LanglandsAssembly.GrandRHFourierClosure.abs_offDiagonal_le_mass
#print axioms LanglandsAssembly.GrandRHFourierClosure.positiveToeplitz_iff_weightedL1
#print axioms LanglandsAssembly.GrandRHFourierClosure.hvrTransfer_iff_weightedL1
#print axioms LanglandsAssembly.GrandRHFourierClosure.circleDensity_bounds
#print axioms LanglandsAssembly.GrandRHFourierClosure.densityFourierMoment
#print axioms LanglandsAssembly.GrandRHFourierClosure.circleMomentWitness_of_density
#print axioms LanglandsAssembly.GrandRHFourierClosure.circleMoments_iff_weightedL1
#print axioms LanglandsAssembly.GrandRHFourierClosure.completedRH_iff_automorphicWeightedL1
#print axioms LanglandsAssembly.GrandRHFourierClosure.GRAND_RH_COMPLETED_FROM_WEIGHTED_L1

end LanglandsAssembly.GrandRHFourierClosure

namespace LanglandsAssembly.GrandRHNativeCircle

open GrandRHArithmeticSkeleton GrandRHAxiomTransport GrandRHFourierClosure

example (c : ℕ → ℂ) : WeightedL2 c ↔ WeightedL1 c :=
  weightedL2_iff_weightedL1 c

example : CircleFourierBase := nativeCircleFourierBase

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obs : TaylorObstruction A) :
    AutomorphicWeightedL2 A → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U E tail obs

#print axioms LanglandsAssembly.GrandRHNativeCircle.weightedL2_iff_weightedL1
#print axioms LanglandsAssembly.GrandRHNativeCircle.positiveToeplitz_iff_weightedL2
#print axioms LanglandsAssembly.GrandRHNativeCircle.haarIntegral_fourier
#print axioms LanglandsAssembly.GrandRHNativeCircle.normalizedCircleMeasure_mixedOrthogonal
#print axioms LanglandsAssembly.GrandRHNativeCircle.nativeCircleFourierBase
#print axioms LanglandsAssembly.GrandRHNativeCircle.circleMoments_iff_weightedL2_nativeBase
#print axioms LanglandsAssembly.GrandRHNativeCircle.completedRH_iff_automorphicWeightedL2
#print axioms LanglandsAssembly.GrandRHNativeCircle.GRAND_RH_COMPLETED_FROM_WEIGHTED_L2

end LanglandsAssembly.GrandRHNativeCircle

namespace LanglandsAssembly.GrandRHNativeDensity

open GrandRHArithmeticSkeleton GrandRHAxiomTransport GrandRHFourierClosure GrandRHNativeCircle

example (c : ℕ → ℂ) : CircleMoments c ↔ WeightedL2 c :=
  circleMoments_iff_weightedL2_native c

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obs : TaylorObstruction A) :
    AutomorphicCircleMoments A → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_CIRCLE_MOMENTS A C U E tail obs

#print axioms LanglandsAssembly.GrandRHNativeDensity.circleSeries_continuousOn
#print axioms LanglandsAssembly.GrandRHNativeDensity.circleDensity_aemeasurable
#print axioms LanglandsAssembly.GrandRHNativeDensity.harmonic_hasSum
#print axioms LanglandsAssembly.GrandRHNativeDensity.densityCorrection_integral
#print axioms LanglandsAssembly.GrandRHNativeDensity.densityExpansion_native
#print axioms LanglandsAssembly.GrandRHNativeDensity.densityMoment_native
#print axioms LanglandsAssembly.GrandRHNativeDensity.circleMomentWitness_native
#print axioms LanglandsAssembly.GrandRHNativeDensity.circleMoments_iff_weightedL2_native
#print axioms LanglandsAssembly.GrandRHNativeDensity.completedRH_iff_automorphicCircleMoments
#print axioms LanglandsAssembly.GrandRHNativeDensity.GRAND_RH_COMPLETED_FROM_CIRCLE_MOMENTS

end LanglandsAssembly.GrandRHNativeDensity

namespace LanglandsAssembly.GrandRHNativeAAUR

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHFourierClosure GrandRHNativeCircle GrandRHNativeDensity

example (c : ℕ → ℂ) : AAUR c ↔ WeightedL2 c :=
  aaur_iff_weightedL2 c

example (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obs : TaylorObstruction A) :
    AutomorphicAAUR A → GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_AAUR A C U E tail obs

#print axioms LanglandsAssembly.GrandRHNativeAAUR.unitMultiplierIsometry
#print axioms LanglandsAssembly.GrandRHNativeAAUR.coordinate_conjugate_cancel
#print axioms LanglandsAssembly.GrandRHNativeAAUR.circleUnitary
#print axioms LanglandsAssembly.GrandRHNativeAAUR.inner_circlePower
#print axioms LanglandsAssembly.GrandRHNativeAAUR.aaurWitness_of_circleMoments
#print axioms LanglandsAssembly.GrandRHNativeAAUR.aaur_iff_weightedL2
#print axioms LanglandsAssembly.GrandRHNativeAAUR.aaurResolvent_isUnit
#print axioms LanglandsAssembly.GrandRHNativeAAUR.aaurResolvent_hasSum
#print axioms LanglandsAssembly.GrandRHNativeAAUR.aaurScalarResolvent_hasSum
#print axioms LanglandsAssembly.GrandRHNativeAAUR.completedRH_iff_automorphicAAUR
#print axioms LanglandsAssembly.GrandRHNativeAAUR.GRAND_RH_COMPLETED_FROM_AAUR

end LanglandsAssembly.GrandRHNativeAAUR

namespace LanglandsAssembly.GrandRHPrimeTail

#print axioms LanglandsAssembly.GrandRHPrimeTail.norm_sub_finsetSum_le_majorant
#print axioms LanglandsAssembly.GrandRHPrimeTail.exponentialTail_of_primeMoment
#print axioms LanglandsAssembly.GrandRHPrimeTail.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_PRIME_MOMENT

end LanglandsAssembly.GrandRHPrimeTail

namespace LanglandsAssembly.GrandRHTaylorObstruction

#print axioms LanglandsAssembly.GrandRHTaylorObstruction.analyticODE_zeroFree
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.radius_ge_of_coefficientBound
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.zeroFree_of_logarithmicCoefficientBound
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.logarithmicTaylor_obstruction_of_diskZero
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.taylorObstruction_of_cayleyAnalytic
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.GRAND_RH_COMPLETED_FROM_REGISTERED_HVR_AND_ANALYTIC_DATA

end LanglandsAssembly.GrandRHTaylorObstruction

namespace LanglandsAssembly.GrandRHCayleyGeometry

#print axioms LanglandsAssembly.GrandRHCayleyGeometry.inversePrimeCayley_normSq_gap
#print axioms LanglandsAssembly.GrandRHCayleyGeometry.inversePrimeCayley_norm_lt_one
#print axioms LanglandsAssembly.GrandRHCayleyGeometry.primeCayley_inverse
#print axioms LanglandsAssembly.GrandRHCayleyGeometry.rightZeroReadout_native
#print axioms LanglandsAssembly.GrandRHCayleyGeometry.no_raw_normalized_moment_lift_at_constantPoleFactor
#print axioms LanglandsAssembly.GrandRHTaylorObstruction.taylorObstruction_of_holomorphy

end LanglandsAssembly.GrandRHCayleyGeometry

namespace LanglandsAssembly.GrandRHLaguerreEnvelope

#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.choose_mul_four_pow_le
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.choose_le_five_pow_div
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.laguerreOne_abs_le_exp
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.five_div_exp_two_le
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.cutoff_log_lower
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.laguerreTailEnvelope_native
#print axioms LanglandsAssembly.GrandRHLaguerreEnvelope.exponentialTail_of_primeIdentity_and_absoluteMoment

end LanglandsAssembly.GrandRHLaguerreEnvelope

namespace LanglandsAssembly.GrandRHNativeAnalyticClosure

#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.PrimeCayleyAnalyticInputs.exponentialTail
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.PrimeCayleyAnalyticInputs.taylorObstruction
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_ANALYTIC_INPUTS
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.GRAND_RH_COMPLETED_FROM_AAUR_AND_ANALYTIC_INPUTS

end LanglandsAssembly.GrandRHNativeAnalyticClosure

namespace LanglandsAssembly.GrandRHPoleRegularization

#print axioms LanglandsAssembly.GrandRHPoleRegularization.logarithmicTaylor_congr_germ
#print axioms LanglandsAssembly.GrandRHPoleRegularization.continuation_taylor_eq
#print axioms LanglandsAssembly.GrandRHPoleRegularization.continuation_rightZeroReadout
#print axioms LanglandsAssembly.GrandRHPoleRegularization.taylorObstruction_of_continuation
#print axioms LanglandsAssembly.GrandRHPoleRegularization.continuation_of_cayleyAnalyticData
#print axioms LanglandsAssembly.GrandRHPoleRegularization.GRAND_RH_COMPLETED_FROM_CONTINUATION_AND_WEIGHTED_L2
#print axioms LanglandsAssembly.GrandRHPoleRegularization.GRAND_RH_COMPLETED_FROM_CONTINUATION_AND_AAUR

end LanglandsAssembly.GrandRHPoleRegularization

namespace LanglandsAssembly.GrandRHNativeAnalyticClosure

#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.PrimeCayleyContinuationInputs.exponentialTail
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.PrimeCayleyContinuationInputs.taylorObstruction
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_CONTINUATION_INPUTS
#print axioms LanglandsAssembly.GrandRHNativeAnalyticClosure.GRAND_RH_COMPLETED_FROM_AAUR_AND_CONTINUATION_INPUTS

end LanglandsAssembly.GrandRHNativeAnalyticClosure

namespace LanglandsAssembly.GrandRHTaylorEquivalence

#print axioms LanglandsAssembly.GrandRHTaylorEquivalence.logarithmicTaylor_subexponential_of_zeroFree
#print axioms LanglandsAssembly.GrandRHTaylorEquivalence.logarithmicTaylor_subexponential_iff_zeroFree
#print axioms LanglandsAssembly.GrandRHTaylorEquivalence.noRightZeroTaylorControl_of_continuation
#print axioms LanglandsAssembly.GrandRHTaylorEquivalence.GRAND_RH_iff_finiteArithmeticBound_of_continuation

end LanglandsAssembly.GrandRHTaylorEquivalence

namespace LanglandsAssembly.GrandRHCompletedEquivalence

#print axioms LanglandsAssembly.GrandRHCompletedEquivalence.completedRH_iff_weightedL2_of_continuationInputs
#print axioms LanglandsAssembly.GrandRHCompletedEquivalence.completedRH_iff_aaur_of_continuationInputs
#print axioms LanglandsAssembly.GrandRHCompletedEquivalence.completedRH_iff_on_of_exhaustiveCoverage
#print axioms LanglandsAssembly.GrandRHCompletedEquivalence.GRAND_RH_COMPLETED_ON_IFF_WEIGHTED_L2
#print axioms LanglandsAssembly.GrandRHCompletedEquivalence.GRAND_RH_COMPLETED_ON_IFF_AAUR

end LanglandsAssembly.GrandRHCompletedEquivalence

namespace LanglandsAssembly.GrandRHEulerTaylorExchange

#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.fullPrimeTerm_norm_le_global
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.fullPrimeTerm_summable
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.primeLaguerreDouble_summable
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.primeCayleySummand_hasSum
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.primeLaguerreCoefficient_hasSum
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.cayleyLogDerivative_analyticAt_of_continuation
#print axioms LanglandsAssembly.GrandRHEulerTaylorExchange.primeLaguerreIdentity_of_eulerGerm

end LanglandsAssembly.GrandRHEulerTaylorExchange

namespace LanglandsAssembly.GrandRHLaguerreGenerating

#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.laguerreGrid_norm_le
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.laguerreGrid_summable
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.laguerreGrid_row
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.laguerreGrid_column_hasSum
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.scalarLaguerreExpansion_native
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.primeLaguerreIdentity_of_eulerGerm_native
#print axioms LanglandsAssembly.GrandRHLaguerreGenerating.continuationInputs_of_eulerGerm

end LanglandsAssembly.GrandRHLaguerreGenerating

namespace LanglandsAssembly.GrandRHPrincipalZeta

#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zeta_absolutePrimeMoment
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zeta_logDerivative_hasSum
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zeta_zeroReflection
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.primeCayley_re_gt_half_of_disk
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.primeCayley_analyticAt_of_disk
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zetaPoleCleared_one
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zetaPoleCleared_eq
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zetaPoleCleared_analyticAt
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zetaPoleCleared_ne_zero_of_one_le_re
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.primeCayley_eventually_one_lt_re
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zetaContinuation
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zeta_poleLogDerivative_analyticAt
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.zeta_continuationDiskExactness
#print axioms LanglandsAssembly.GrandRHPrincipalZeta.ZETA_STRIP_RH_IFF_FINITE_PRIME_LAGUERRE

end LanglandsAssembly.GrandRHPrincipalZeta
