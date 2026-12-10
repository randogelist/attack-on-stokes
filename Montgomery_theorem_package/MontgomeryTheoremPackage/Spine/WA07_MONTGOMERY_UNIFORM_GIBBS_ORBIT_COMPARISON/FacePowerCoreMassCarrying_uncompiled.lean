import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreMassCarryingIndependent_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceTolerancePowerCore_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Deterministic sparse budget: among the thin-core coordinates, retain exactly
those with ordinate at most the tolerance power height T^(1-delta), all with
one common finite coefficient budget M.
-/
noncomputable def facePowerCoreSparseBudget
    (δ : ℝ) (H M : ℕ) : FaceCoreSparseBudget H :=
  fun s => if s.1.im ≤ facePowerCoreHeight δ H then M else 0

theorem facePowerCoreSparseBudget_common
    {δ : ℝ} {H M : ℕ} (hM : 0 < M) :
    FaceSparseCommonBudgetAt (facePowerCoreSparseBudget δ H M) M := by
  refine ⟨hM, ?_⟩
  intro s
  unfold facePowerCoreSparseBudget
  split_ifs <;> simp

/--
Classical omitted-mass transport for the deterministic power core.

This is a theorem-port target from Riemann--von Mangoldt plus partial
summation. It carries no small-divisor or recurrence content.
-/
def FacePowerCoreSparseOmittedMassPort : Prop :=
  ∀ δ : ℝ, FacePowerCoreSlack δ →
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ H M : ℕ,
        N ≤ H → 0 < M →
        faceSparseOmittedMass (facePowerCoreSparseBudget δ H M) ≤
          (((2 * δ - δ ^ 2) / (2 * Real.pi)) + η) *
            (faceLogScale H) ^ 2

/--
Concrete arithmetic donor on the deterministic power core.

For each requested precision choose a fixed power loss delta, a finite common
budget M and one fixed face slack. Cofinally in height, every nonzero bounded
integer form supported on the retained power core has gap at least Delta,
with the critical block long enough that 1/(Y Delta) is small.
-/
def CanonicalFacePowerCoreMIndependenceGapLaw : Prop :=
  ∀ slack₀ M₀ : ℕ,
    ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, FacePowerCoreSlack δ ∧
        (2 * δ - δ ^ 2) / (2 * Real.pi) ≤ η / 2 ∧
        ∃ M : ℕ, M₀ ≤ M ∧ 0 < M ∧
          (1 : ℝ) / (M : ℝ) ^ 2 ≤ η ∧
          ∃ slack : ℕ, slack₀ ≤ slack ∧
            ∀ H₀ : ℕ,
              ∃ H : ℕ, H₀ ≤ H ∧ positiveFaceActive H ∧
                ∃ gap : ℝ, 0 < gap ∧
                  2 * Real.pi ≤ faceBlockY slack H * gap ∧
                  1 / (faceBlockY slack H * gap) ≤ η ∧
                  (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
                    FaceCoreModeWithinSparseBudget
                      (facePowerCoreSparseBudget δ H M) k →
                    (∃ s, k s ≠ 0) →
                    gap ≤ |faceCoreLinearForm H k|)

/--
The deterministic power-core arithmetic donor plus the classical omitted-mass
port supplies the abstract mass-carrying bounded-independence law.
-/
theorem powerCoreMIndependence_to_massCarrying
    (hTail : FacePowerCoreSparseOmittedMassPort)
    (hLaw : CanonicalFacePowerCoreMIndependenceGapLaw) :
    CanonicalFaceMassCarryingIndependenceLaw := by
  intro slack₀ M₀ η hη
  obtain ⟨δ, hδ, hfrac, M, hM₀, hM, hMinv,
    slack, hslack, hGap⟩ := hLaw slack₀ M₀ η hη
  obtain ⟨Nt, hTailδ⟩ := hTail δ hδ (η / 2) (by linarith)
  refine ⟨M, hM₀, hM, hMinv, slack, hslack, ?_⟩
  intro H₀
  obtain ⟨H, hH, hActive, gap, hgap, hloc, hlocInv, hforms⟩ :=
    hGap (max H₀ Nt)
  have hHbase : H₀ ≤ H := (le_max_left H₀ Nt).trans hH
  have hHt : Nt ≤ H := (le_max_right H₀ Nt).trans hH
  let B : FaceCoreSparseBudget H := facePowerCoreSparseBudget δ H M
  let W : FaceMassCarryingIndependentWitness slack H M :=
    { budget := B
      commonBudget := by
        dsimp [B]
        exact facePowerCoreSparseBudget_common hM
      gap := gap
      gap_pos := hgap
      localization := hloc
      independent := by
        intro k hk hknz
        dsimp [B] at hk
        exact hforms k hk hknz }
  have hOmitRaw := hTailδ H M hHt hM
  have hcoeff :
      (2 * δ - δ ^ 2) / (2 * Real.pi) + η / 2 ≤ η := by
    linarith
  have hOmit :
      faceSparseOmittedMass W.budget ≤
        η * (faceLogScale H) ^ 2 := by
    dsimp [W, B]
    exact hOmitRaw.trans
      (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  exact ⟨H, hHbase, hActive, W, hOmit, hlocInv⟩

/--
With the classical face-mass upper bound, the deterministic power-core donor
therefore supplies the exact hybrid sparse face law.
-/
theorem powerCoreMIndependence_to_hybrid
    (hMass : PositiveFaceMassUpper)
    (hTail : FacePowerCoreSparseOmittedMassPort)
    (hLaw : CanonicalFacePowerCoreMIndependenceGapLaw) :
    CanonicalFaceCoreSparseHybridScalarLaw :=
  massCarryingIndependence_to_hybrid hMass
    (powerCoreMIndependence_to_massCarrying hTail hLaw)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
