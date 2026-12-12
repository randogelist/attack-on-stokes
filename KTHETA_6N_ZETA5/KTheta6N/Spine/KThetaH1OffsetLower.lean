import KTheta6N.Spine.KThetaH1TrialConstant

/-!
Internal uncompiled candidate.  The finite-mass transfer below is conditional
on the displayed individual log lower bounds.  It is not an identification
of the real analytic offset, a proof of the logarithmic bounds, or a proof of
the H1 potential cap. No Lean invocation or axiom audit has occurred.
-/

namespace KTheta.H1OffsetLower
noncomputable section
open scoped BigOperators

def proposedOffset : ℝ :=
  2 * ∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
    Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4)

/-- Weighted lower-bound transfer using the actual frozen mass vector. -/
theorem proposedOffset_lower
    (hlog : ∀ j : Fin 10,
      -(10 : ℝ) ≤ Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4)) :
    -(15 : ℝ) ≤ proposedOffset := by
  have hsum :
      (∑ j : Fin 10, MoEnergyAmend.comparisonMass j * (-(10 : ℝ))) ≤
      ∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
        Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4) := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hlog j)
      (H1TrialConstant.comparison_data_nonnegative j).1
  have hconst :
      (∑ j : Fin 10, MoEnergyAmend.comparisonMass j * (-(10 : ℝ))) =
        -(15/2 : ℝ) := by
    rw [← Finset.sum_mul, MoEnergyAmend.comparisonMass_sum]
    norm_num
  rw [hconst] at hsum
  unfold proposedOffset
  linarith

/-- This purely numerical comparison feeds a tail bound strictly below −18.
The semantic identification of `proposedOffset` remains separate. -/
theorem proposedCap_gt_neg_eighteen
    (hlog : ∀ j : Fin 10,
      -(10 : ℝ) ≤ Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4)) :
    -(18 : ℝ) < proposedOffset - 157/100 := by
  have h := proposedOffset_lower hlog
  linarith

end
end KTheta.H1OffsetLower
