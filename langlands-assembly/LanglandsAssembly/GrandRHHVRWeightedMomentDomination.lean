import LanglandsAssembly.GrandRHNativePrimeMomentReceiving
import LanglandsAssembly.PLSIHVRSatakeTransport

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRWeightedMomentDomination

open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHNativeCircle
open GrandRHNativePrimeMomentReceiving
open GrandRHPrimeTail
open PLSIAxiomatic

/-!
# Weighted positive-HVR moment domination

The natural HVR comparison is with the weighted arithmetic sequence
`weightedCoefficient c b k = c k / b^k`, not with the raw coefficients.
This is exactly aligned with the definition of subexponential growth.

For each automorphic datum and each b>1, it is enough to dominate the weighted
coefficient by a nonnegative constant times a normalized HVR moment.  Since
those moments lie in [0,1], the required b-exponential coefficient bound
follows immediately.
-/

/-- Datumwise positive-HVR moment control of the weighted prime-Laguerre
sequence.  The HVR endpoint may depend on the automorphic datum; the comparison
constant may also depend on b, exactly as allowed by subexponential growth. -/
structure AutomorphicHVRWeightedMomentDomination (A : AutomorphicData) where
  endpoint : A.Datum → HVRPositiveResolvent
  constant : A.Datum → ℝ → ℝ
  constant_nonneg :
    ∀ (D : A.Datum) (b : ℝ), 1 < b → 0 ≤ constant D b
  dominate :
    ∀ (D : A.Datum) (b : ℝ), 1 < b →
      ∀ k : ℕ,
        ‖weightedCoefficient (finitePrimeLaguerre A D) b k‖ ≤
          constant D b * (endpoint D).actualNormalizedMoment k

/-- Weighted positive-HVR moment domination gives exactly the subexponential
finite arithmetic bound. -/
theorem subexponential_of_HVRWeightedMomentDomination
    (A : AutomorphicData)
    (L : AutomorphicHVRWeightedMomentDomination A)
    (D : A.Datum) :
    Subexponential (finitePrimeLaguerre A D) := by
  intro b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  refine ⟨L.constant D b, L.constant_nonneg D b hb, ?_⟩
  intro k
  have hm := HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (L.endpoint D) k
  have hw :
      ‖weightedCoefficient (finitePrimeLaguerre A D) b k‖ ≤
        L.constant D b := by
    calc
      ‖weightedCoefficient (finitePrimeLaguerre A D) b k‖ ≤
          L.constant D b * (L.endpoint D).actualNormalizedMoment k :=
        L.dominate D b hb k
      _ ≤ L.constant D b * 1 :=
        mul_le_mul_of_nonneg_left hm.2 (L.constant_nonneg D b hb)
      _ = L.constant D b := by ring
  rw [norm_weightedCoefficient (finitePrimeLaguerre A D) b hb0 k] at hw
  exact (div_le_iff₀ (pow_pos hb0 k)).mp hw

/-- The weighted HVR domination closes the native automorphic weighted-L2
frontier. -/
theorem automorphicWeightedL2_of_HVRWeightedMomentDomination
    (A : AutomorphicData)
    (L : AutomorphicHVRWeightedMomentDomination A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_HVRWeightedMomentDomination A L D)

/-- The weighted HVR domination plus the explicit prime-tail package closes
completed Grand RH on the covered automorphic universe. -/
theorem GRAND_RH_COMPLETED_FROM_HVR_WEIGHTED_MOMENT_DOMINATION
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (L : AutomorphicHVRWeightedMomentDomination A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_HVRWeightedMomentDomination A L)

end GrandRHHVRWeightedMomentDomination
end LanglandsAssembly
