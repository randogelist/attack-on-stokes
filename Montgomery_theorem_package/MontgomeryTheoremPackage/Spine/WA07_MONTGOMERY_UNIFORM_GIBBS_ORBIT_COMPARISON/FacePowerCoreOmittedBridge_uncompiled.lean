import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FacePowerCoreMassCarrying_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumCarrierEmbedding_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Reciprocal tail mass on the literal critical-zero carrier in (U,T]. -/
noncomputable def criticalReciprocalTailMass (U T : ℝ) : ℝ :=
  2 * ∑ s : ZetaCriticalZeroUpToHeight T,
    if U < s.1.im then
      (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im
    else 0

theorem criticalReciprocalTailTerm_nonneg
    {U T : ℝ} (s : ZetaCriticalZeroUpToHeight T) :
    0 ≤ if U < s.1.im then
      (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im else 0 := by
  split_ifs with hs
  · positivity
  · norm_num

/-- The zero-coordinate version of the core reciprocal-weight bound. -/
theorem faceCoreWeightAtZero_le_reciprocal
    (H : ℕ) (s : ZetaCriticalZeroUpToHeight (faceCoreHeight H)) :
    faceCoreWeightAtZero H s ≤
      2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im := by
  let i := (faceCoreIndexEquivZero H).symm s
  have h := faceCore_weight_le_reciprocal H i
  simpa [faceCoreWeightAtZero, i] using h

/--
The omitted sparse power-core mass is bounded by the full reciprocal tail
from U=T^(1-delta) to T.
-/
theorem facePowerCoreSparseOmittedMass_le_tail
    {δ : ℝ} {H M : ℕ} (hM : 0 < M) :
    faceSparseOmittedMass (facePowerCoreSparseBudget δ H M) ≤
      criticalReciprocalTailMass (facePowerCoreHeight δ H) (faceHeight H) := by
  classical
  let e : ZetaCriticalZeroUpToHeight (faceCoreHeight H) ↪
      ZetaCriticalZeroUpToHeight (faceHeight H) :=
    zetaCriticalZeroUpToHeightEmbedding (faceCoreHeight_le_faceHeight H)
  let U := facePowerCoreHeight δ H
  let f : ZetaCriticalZeroUpToHeight (faceHeight H) → ℝ :=
    fun s => if U < s.1.im then
      2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im else 0
  have hf : ∀ s, 0 ≤ f s := by
    intro s
    dsimp [f]
    split_ifs <;> positivity
  have hpoint :
      ∀ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (if facePowerCoreSparseBudget δ H M s = 0 then
            faceCoreWeightAtZero H s else 0) ≤ f (e s) := by
    intro s
    by_cases hs : s.1.im ≤ U
    · have hbudget : facePowerCoreSparseBudget δ H M s = M := by
        simp [facePowerCoreSparseBudget, U, hs]
      have hMne : M ≠ 0 := Nat.ne_of_gt hM
      rw [hbudget]
      simp [hMne]
    · have hU : U < s.1.im := lt_of_not_ge hs
      have hbudget : facePowerCoreSparseBudget δ H M s = 0 := by
        simp [facePowerCoreSparseBudget, U, hs]
      rw [hbudget]
      have hrec := faceCoreWeightAtZero_le_reciprocal H s
      dsimp [f, e, zetaCriticalZeroUpToHeightEmbedding]
      rw [if_pos hU]
      exact hrec
  have hcore :
      faceSparseOmittedMass (facePowerCoreSparseBudget δ H M) ≤
        ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), f (e s) := by
    unfold faceSparseOmittedMass
    exact Finset.sum_le_sum fun s _ => hpoint s
  have hsubset :
      (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), f (e s)) ≤
        ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H), f s := by
    calc
      (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), f (e s))
          = ∑ s ∈ (Finset.univ.map e), f s := by
              rw [Finset.sum_map]
      _ ≤ ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H), f s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by simp) (by intro s _ _; exact hf s)
  calc
    faceSparseOmittedMass (facePowerCoreSparseBudget δ H M)
      ≤ ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), f (e s) := hcore
    _ ≤ ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H), f s := hsubset
    _ = criticalReciprocalTailMass U (faceHeight H) := by
      unfold criticalReciprocalTailMass
      dsimp [f]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring

/-- Existing power-core reciprocal tail law is exactly a bound on this tail. -/
theorem facePowerCoreTailLaw_eq_tailMass
    (hTail : FacePowerCoreTailLaw) :
    ∀ δ : ℝ, FacePowerCoreSlack δ →
      ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
          criticalReciprocalTailMass
              (facePowerCoreHeight δ H) (faceHeight H) ≤
            (((2 * δ - δ ^ 2) / (2 * Real.pi)) + η) *
              (faceLogScale H) ^ 2 := by
  intro δ hδ η hη
  obtain ⟨N, hN⟩ := hTail δ hδ η hη
  refine ⟨N, ?_⟩
  intro H hH
  simpa [criticalReciprocalTailMass] using hN H hH

/--
The previously prepared classical power-core tail law supplies the exact
sparse omitted-mass port; no extra analytical input is required.
-/
theorem powerCoreTailLaw_to_sparseOmittedMassPort
    (hTail : FacePowerCoreTailLaw) :
    FacePowerCoreSparseOmittedMassPort := by
  intro δ hδ η hη
  obtain ⟨N, hN⟩ := facePowerCoreTailLaw_eq_tailMass hTail δ hδ η hη
  refine ⟨N, ?_⟩
  intro H M hH hM
  exact (facePowerCoreSparseOmittedMass_le_tail (δ := δ) (H := H) hM).trans
    (hN H hH)

/--
Fully composed deterministic power-core face route.

The only arithmetic research input is `CanonicalFacePowerCoreMIndependenceGapLaw`;
the face-mass upper bound and power-core reciprocal tail are classical support.
-/
theorem powerCoreArithmetic_to_hybrid
    (hMass : PositiveFaceMassUpper)
    (hTail : FacePowerCoreTailLaw)
    (hArithmetic : CanonicalFacePowerCoreMIndependenceGapLaw) :
    CanonicalFaceCoreSparseHybridScalarLaw :=
  powerCoreMIndependence_to_hybrid hMass
    (powerCoreTailLaw_to_sparseOmittedMassPort hTail)
    hArithmetic

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
