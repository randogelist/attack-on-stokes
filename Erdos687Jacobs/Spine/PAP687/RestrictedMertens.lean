import Spine.PAP687.ResidualConvolution

/-!
PAP-687 downstream prelean: finite restricted-convolution receiver.

The smooth-support set and its coefficients are supplied as a
finite index set. A prefix estimate for the residual Möbius
character sum transfers to the convolution by an explicit
weighted triangle bound. No Mertens estimate is proved here.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Finite weighted convolution of a residual prefix sequence. -/
def restrictedConvolution
    (A : Finset ℕ) (weight : ℕ → ℂ)
    (prefix : ℕ → ℂ) (scale : ℕ → ℕ) : ℂ :=
  ∑ a ∈ A, weight a * prefix (scale a)

/-- Absolute coefficient mass of the finite support. -/
def restrictedCoefficientMass
    (A : Finset ℕ) (weight : ℕ → ℂ) : ℝ :=
  ∑ a ∈ A, ‖weight a‖

/-- A uniform prefix envelope transfers to the restricted convolution. -/
theorem restrictedConvolution_bound
    (A : Finset ℕ) (weight : ℕ → ℂ)
    (prefix : ℕ → ℂ) (scale : ℕ → ℕ)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hprefix : ∀ a ∈ A, ‖prefix (scale a)‖ ≤ bound) :
    ‖restrictedConvolution A weight prefix scale‖ ≤
      restrictedCoefficientMass A weight * bound := by
  classical
  unfold restrictedConvolution restrictedCoefficientMass
  calc
    ‖∑ a ∈ A, weight a * prefix (scale a)‖
        ≤ ∑ a ∈ A, ‖weight a * prefix (scale a)‖ :=
          norm_sum_le _ _
    _ = ∑ a ∈ A, ‖weight a‖ * ‖prefix (scale a)‖ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [norm_mul]
    _ ≤ ∑ a ∈ A, ‖weight a‖ * bound := by
          refine Finset.sum_le_sum fun a ha => ?_
          exact mul_le_mul_of_nonneg_left (hprefix a ha) (norm_nonneg _)
    _ = (∑ a ∈ A, ‖weight a‖) * bound := by
          rw [Finset.sum_mul]

/-- A quantitative receiver records exactly how much coefficient
mass the support decomposition is allowed to consume. -/
structure RestrictedPacketBudget
    (A : Finset ℕ) (weight : ℕ → ℂ) where
  residualBound : ℝ
  residualBound_nonneg : 0 ≤ residualBound
  coefficientMassBound : ℝ
  coefficientMassBound_nonneg : 0 ≤ coefficientMassBound
  coefficientMass_le : restrictedCoefficientMass A weight ≤ coefficientMassBound

theorem restrictedConvolution_budget
    (A : Finset ℕ) (weight : ℕ → ℂ)
    (prefix : ℕ → ℂ) (scale : ℕ → ℕ)
    (B : RestrictedPacketBudget A weight)
    (hprefix : ∀ a ∈ A, ‖prefix (scale a)‖ ≤ B.residualBound) :
    ‖restrictedConvolution A weight prefix scale‖ ≤
      B.coefficientMassBound * B.residualBound := by
  exact (restrictedConvolution_bound A weight prefix scale
    B.residualBound B.residualBound_nonneg hprefix).trans
      (mul_le_mul_of_nonneg_right B.coefficientMass_le
        B.residualBound_nonneg)

end Erdos687Jacobs.Spine.PAP687
