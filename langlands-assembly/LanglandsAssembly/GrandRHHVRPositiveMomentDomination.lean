import LanglandsAssembly.GrandRHHVRPositiveMomentLift

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRPositiveMomentDomination

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHNativePrimeMomentReceiving
open GrandRHPrimeTail
open GrandRHPositiveMomentLift
open GrandRHHVRPositiveMomentLift
open PLSIAxiomatic

/-!
# Positive HVR moment domination

Exact equality between complex prime-Laguerre coefficients and real HVR
moments is stronger than needed.  The natural receiving condition is a
datumwise nonnegative domination by the positive HVR moments.

Because every normalized HVR moment lies in [0,1], such domination gives a
uniform coefficient bound for each datum, hence subexponential growth,
weighted-L2, AAUR, and the existing completed-Grand-RH receiver.
-/

/-- A datumwise positive-HVR moment majorant for the finite prime-Laguerre
sequence.  No RH, Grand-RH, weighted-L2, or AAUR conclusion is stored. -/
structure AutomorphicHVRPositiveMomentDomination (A : AutomorphicData) where
  endpoint : A.Datum → HVRPositiveResolvent
  constant : A.Datum → ℝ
  constant_nonneg : ∀ D : A.Datum, 0 ≤ constant D
  dominate :
    ∀ (D : A.Datum) (k : ℕ),
      ‖finitePrimeLaguerre A D k‖ ≤
        constant D * (endpoint D).actualNormalizedMoment k

private theorem one_le_pow_of_one_lt (b : ℝ) (hb : 1 < b) :
    ∀ k : ℕ, (1 : ℝ) ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have hb1 : (1 : ℝ) ≤ b := le_of_lt hb
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ b ^ k * b :=
          mul_le_mul ih hb1 (by norm_num) (pow_nonneg (by linarith) k)
        _ = b ^ (k + 1) := by rw [pow_succ]

/-- Positive-HVR moment domination gives the exact subexponential arithmetic
frontier needed by the Grand-RH skeleton. -/
theorem subexponential_of_positiveHVRMomentDomination
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentDomination A)
    (D : A.Datum) :
    Subexponential (finitePrimeLaguerre A D) := by
  intro b hb
  refine ⟨L.constant D, L.constant_nonneg D, ?_⟩
  intro k
  have hm := HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (L.endpoint D) k
  calc
    ‖finitePrimeLaguerre A D k‖ ≤
        L.constant D * (L.endpoint D).actualNormalizedMoment k :=
      L.dominate D k
    _ ≤ L.constant D * 1 :=
      mul_le_mul_of_nonneg_left hm.2 (L.constant_nonneg D)
    _ = L.constant D := by ring
    _ ≤ L.constant D * b ^ k := by
      have hp : (1 : ℝ) ≤ b ^ k := one_le_pow_of_one_lt b hb k
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hp (L.constant_nonneg D)

/-- The domination interface closes the automorphic weighted-L2 frontier. -/
theorem automorphicWeightedL2_of_positiveHVRMomentDomination
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentDomination A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_positiveHVRMomentDomination A L D)

/-- Exact equality is a special case of domination with constant one. -/
def dominationOfExactMomentLift
    (A : AutomorphicData)
    (L : GrandRHHVRPositiveMomentLift.AutomorphicHVRPositiveMomentLift A) :
    AutomorphicHVRPositiveMomentDomination A where
  endpoint := L.endpoint
  constant := fun _ => 1
  constant_nonneg := fun _ => by norm_num
  dominate := by
    intro D k
    have hm := HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (L.endpoint D) k
    rw [L.moment_eq D k, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hm.1]
    simpa using hm.2

/-- Positive-HVR moment domination plus the explicit prime-tail package closes
completed Grand RH on the covered automorphic universe. -/
theorem GRAND_RH_COMPLETED_FROM_HVR_POSITIVE_MOMENT_DOMINATION
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (L : AutomorphicHVRPositiveMomentDomination A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_positiveHVRMomentDomination A L)

end GrandRHHVRPositiveMomentDomination
end LanglandsAssembly
