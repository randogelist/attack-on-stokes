import LanglandsAssembly.GrandRHNativePrimeMomentReceiving
import LanglandsAssembly.PLSIHVRSatakeTransport
import LanglandsAssembly.ATierableAxiomEndpoints

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRPositiveMomentLift

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHNativePrimeMomentReceiving
open GrandRHPrimeTail
open GrandRHAxiomTransport
open PLSIAxiomatic

/-
# Positive HVR moment lift to the automorphic weighted-L2 frontier

Unlike the Bernstein-growth HVR endpoint, HVRPositiveResolvent carries an
actual probability measure supported on [0,1] and exact normalized moments.

The missing cross-family content is therefore isolated as a datumwise lift:
for each automorphic datum, provide such an HVR endpoint and identify its
normalized moments with the finite prime-Laguerre sequence.

No Grand-RH, RH, weighted-L2, AAUR, or finite-arithmetic conclusion is stored
in the lift.
-/

/-- The historical positive-resolvent HVR endpoint. -/
abbrev registeredPositiveHVR : HVRPositiveResolvent :=
  ATierableAxiomEndpoints.hvrResolventEndpoint

/-- Exact cross-family moment identification required to use positive HVR
for an automorphic datum family. -/
structure AutomorphicHVRPositiveMomentLift (A : AutomorphicData) where
  endpoint : A.Datum → HVRPositiveResolvent
  moment_eq :
    ∀ (D : A.Datum) (k : ℕ),
      finitePrimeLaguerre A D k =
        ((endpoint D).actualNormalizedMoment k : ℂ)

/-- Optional principal anchoring to the already registered historical
positive-resolvent endpoint.  The principal field is metadata/compatibility;
the weighted-L2 theorem needs only the datumwise lift above. -/
structure RegisteredAutomorphicHVRPositiveMomentLift (A : AutomorphicData)
    extends AutomorphicHVRPositiveMomentLift A where
  principalDatum : A.Datum
  principal_eq : endpoint principalDatum = registeredPositiveHVR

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

/-- Every lifted positive-HVR moment sequence is subexponential. -/
theorem subexponential_of_positiveHVRMomentLift
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A)
    (D : A.Datum) :
    Subexponential (finitePrimeLaguerre A D) := by
  intro b hb
  refine ⟨1, by norm_num, ?_⟩
  intro k
  have hm := HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (L.endpoint D) k
  rw [L.moment_eq D k, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm.1]
  exact hm.2.trans (one_le_pow_of_one_lt b hb k)

/-- Datumwise positive-HVR moment identification closes the native
automorphic weighted-L2 frontier. -/
theorem automorphicWeightedL2_of_positiveHVRMomentLift
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_positiveHVRMomentLift A L D)

/-- The principal-compatible version has the same consequence. -/
theorem automorphicWeightedL2_of_registeredPositiveHVRMomentLift
    (A : AutomorphicData)
    (L : RegisteredAutomorphicHVRPositiveMomentLift A) :
    AutomorphicWeightedL2 A :=
  automorphicWeightedL2_of_positiveHVRMomentLift A L.toAutomorphicHVRPositiveMomentLift

/-- Positive-HVR moment identification plus the explicit prime-tail package
closes completed Grand RH on the covered automorphic universe. -/
theorem GRAND_RH_COMPLETED_FROM_HVR_POSITIVE_MOMENT_LIFT
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (L : AutomorphicHVRPositiveMomentLift A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_positiveHVRMomentLift A L)

end GrandRHHVRPositiveMomentLift
end LanglandsAssembly
