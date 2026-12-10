import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Chen gain at one selected face height.

A gain A means that one compatible bounded-mode gap is large enough that

  A * M^N <= Y * gap.

Equivalently the localization ratio M^N/(Y*gap) is at most 1/A.
-/
def FaceCoreChenGainAt
    (slack M H : ℕ) (A : ℝ) : Prop :=
  ∃ gap : ℝ, 0 < gap ∧
    (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
      FaceCoreModeWithinFixedBudget M k →
      FaceCoreQuarterCompatible k) ∧
    (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
      FaceCoreModeWithinFixedBudget M k →
      faceCoreLinearForm H k ≠ 0 →
      gap ≤ |faceCoreLinearForm H k|) ∧
    A *
        ((M : ℝ) ^
          (criticalZeroCoordinateCount (faceCoreHeight H)))
      ≤
    faceBlockY slack H * gap

/--
Scalar cofinal Chen-gain law.

After choosing one larger slack and one larger finite coefficient budget, the
Chen gain is unbounded along arbitrarily large face heights.
-/
def CanonicalFaceCoreCofinalChenGain : Prop :=
  ∀ slack₀ M₀ : ℕ,
    1 ≤ M₀ →
      ∃ slack : ℕ, slack₀ ≤ slack ∧
        ∃ M : ℕ, M₀ ≤ M ∧
          ∀ A : ℝ, 0 < A →
            ∀ H₀ : ℕ,
              ∃ H : ℕ, H₀ ≤ H ∧
                FaceCoreChenGainAt slack M H A

/-- Ratio form implies the scalar gain form. -/
theorem cofinalEntropyGap_to_cofinalChenGain
    (h : CanonicalFaceCoreCofinalEntropyGap) :
    CanonicalFaceCoreCofinalChenGain := by
  intro slack₀ M₀ hM₀
  obtain ⟨slack, hslack, M, hM, hLaw⟩ :=
    h slack₀ M₀ hM₀
  refine ⟨slack, hslack, M, hM, ?_⟩
  intro A hA H₀
  obtain ⟨H, hH, gap, hgap, hCompat, hForms, hRatio⟩ :=
    hLaw (1 / A) (by positivity) H₀
  refine ⟨H, hH, gap, hgap, hCompat, hForms, ?_⟩
  have hden :
      0 < faceBlockY slack H * gap := by
    positivity
  have hratio' :
      ((M : ℝ) ^
          (criticalZeroCoordinateCount (faceCoreHeight H)))
        ≤
      (1 / A) * (faceBlockY slack H * gap) := by
    exact (div_le_iff₀ hden).mp hRatio
  have hAne : A ≠ 0 := hA.ne'
  calc
    A *
        ((M : ℝ) ^
          (criticalZeroCoordinateCount (faceCoreHeight H)))
      ≤ A * ((1 / A) * (faceBlockY slack H * gap)) :=
        mul_le_mul_of_nonneg_left hratio' hA.le
    _ = faceBlockY slack H * gap := by
      field_simp [hAne]

/-- Scalar gain form implies the ratio form. -/
theorem cofinalChenGain_to_cofinalEntropyGap
    (h : CanonicalFaceCoreCofinalChenGain) :
    CanonicalFaceCoreCofinalEntropyGap := by
  intro slack₀ M₀ hM₀
  obtain ⟨slack, hslack, M, hM, hLaw⟩ :=
    h slack₀ M₀ hM₀
  refine ⟨slack, hslack, M, hM, ?_⟩
  intro η hη H₀
  obtain ⟨H, hH, gap, hgap, hCompat, hForms, hGain⟩ :=
    hLaw (1 / η) (by positivity) H₀
  refine ⟨H, hH, gap, hgap, hCompat, hForms, ?_⟩
  have hden :
      0 < faceBlockY slack H * gap := by
    positivity
  apply (div_le_iff₀ hden).2
  have hηne : η ≠ 0 := hη.ne'
  calc
    ((M : ℝ) ^
        (criticalZeroCoordinateCount (faceCoreHeight H)))
      =
      η * ((1 / η) *
        ((M : ℝ) ^
          (criticalZeroCoordinateCount (faceCoreHeight H)))) := by
            field_simp [hηne]
    _ ≤ η * (faceBlockY slack H * gap) :=
      mul_le_mul_of_nonneg_left hGain hη.le

/-- Exact equivalence between the ratio and scalar-gain face normal forms. -/
theorem cofinalChenGain_iff_cofinalEntropyGap :
    CanonicalFaceCoreCofinalChenGain ↔
      CanonicalFaceCoreCofinalEntropyGap :=
  ⟨cofinalChenGain_to_cofinalEntropyGap,
    cofinalEntropyGap_to_cofinalChenGain⟩

/--
Research-level semantic alias for the face manifestation of WA07.
-/
abbrev WA07FaceCofinalChenGainResearch : Prop :=
  CanonicalFaceCoreCofinalChenGain

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
