import LanglandsAssembly.GrandRHHVRPositiveMomentLift

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRPositiveMomentNormalization

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHNativePrimeMomentReceiving
open GrandRHPrimeTail
open GrandRHAxiomTransport
open GrandRHHVRPositiveMomentLift
open PLSIAxiomatic

/-!
# Scalar normal form of the positive-HVR moment lift

The completed-Grand-RH theorem from the automorphic positive-HVR moment lift
uses the lift only to prove that every finite prime--Laguerre sequence is
subexponential. The probability-measure endpoint supplies the stronger
pointwise fact that its normalized moments lie in the closed unit interval.

This module isolates that scalar consequence. No selected inhabitant of any
automorphic condition below is asserted.
-/

/-- Every finite prime--Laguerre coefficient is represented by a real number in
the closed unit interval. -/
def AutomorphicRealUnitInterval (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, ∀ k : ℕ,
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      finitePrimeLaguerre A D k = (x : ℂ)

/-- Minimal pointwise consequence needed for the growth step. -/
def AutomorphicUnitDiskBound (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, ∀ k : ℕ,
    ‖finitePrimeLaguerre A D k‖ ≤ 1

/-- A positive-HVR moment lift canonically gives the real unit-interval
realization. -/
theorem realUnitInterval_of_positiveHVRMomentLift
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicRealUnitInterval A := by
  intro D k
  have hm := HVR_NORMALIZED_MOMENT_UNIT_INTERVAL (L.endpoint D) k
  exact
    ⟨(L.endpoint D).actualNormalizedMoment k,
      hm.1, hm.2, L.moment_eq D k⟩

/-- Real unit-interval coefficients lie in the complex unit disk. -/
theorem unitDiskBound_of_realUnitInterval
    (A : AutomorphicData)
    (h : AutomorphicRealUnitInterval A) :
    AutomorphicUnitDiskBound A := by
  intro D k
  obtain ⟨x, hx0, hx1, hx⟩ := h D k
  rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  exact hx1

/-- The full positive-HVR lift factors through the scalar unit-disk bound. -/
theorem unitDiskBound_of_positiveHVRMomentLift
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicUnitDiskBound A :=
  unitDiskBound_of_realUnitInterval A
    (realUnitInterval_of_positiveHVRMomentLift A L)

private theorem one_le_base_pow (b : ℝ) (hb : 1 < b) :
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

/-- A pointwise unit-disk bound is already enough for subexponential growth. -/
theorem subexponential_of_unitDiskBound
    (A : AutomorphicData)
    (h : AutomorphicUnitDiskBound A)
    (D : A.Datum) :
    Subexponential (finitePrimeLaguerre A D) := by
  intro b hb
  refine ⟨1, by norm_num, ?_⟩
  intro k
  exact (h D k).trans (by simpa using one_le_base_pow b hb k)

/-- Hence no moment measure is needed for the weighted-L2 consequence once
the scalar bound is known. -/
theorem automorphicWeightedL2_of_unitDiskBound
    (A : AutomorphicData)
    (h : AutomorphicUnitDiskBound A) :
    AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2
    (subexponential_of_unitDiskBound A h D)

/-- The positive-HVR theorem factors through the scalar unit-disk theorem. -/
theorem automorphicWeightedL2_of_positiveHVRMomentLift_via_scalar
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicWeightedL2 A :=
  automorphicWeightedL2_of_unitDiskBound A
    (unitDiskBound_of_positiveHVRMomentLift A L)

/-- Completed Grand RH needs only the scalar unit-disk bound on the growth side,
plus the already explicit prime-tail, obstruction, completion and coverage
interfaces. -/
theorem GRAND_RH_COMPLETED_FROM_UNIT_DISK_BOUND
    (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A)
    (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A)
    (obs : TaylorObstruction A)
    (h : AutomorphicUnitDiskBound A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT
    A C U coverage I P E obs
    (automorphicWeightedL2_of_unitDiskBound A h)

end GrandRHHVRPositiveMomentNormalization
end LanglandsAssembly
