import KTheta6N.Spine.KThetaH1TrialConstant

/-!
Internal uncompiled candidate: arithmetic needed for the concavity of the
offset-adjusted frozen potential.  This does NOT establish the second
derivative formula, the square-root summand comparison, endpoint continuity,
or the actual potential cap.  No Lean execution or audit has occurred.
-/

namespace KTheta.H1ConcavityArithmetic
noncomputable section
open scoped BigOperators

/-- The field part of the proposed second derivative. -/
def fieldSecond (t : ℝ) : ℝ :=
  2 / (t^2 + 1) - (5/4 : ℝ) / (t^2 + 1/64)

/-- Below the exact switching point, the field alone is strictly concave. -/
theorem fieldSecond_neg_of_small (t : ℝ) (hsmall : t^2 < 13/8) :
    fieldSecond t < 0 := by
  have ha : 0 < t^2 + 1 := by positivity
  have hb : 0 < t^2 + 1/64 := by positivity
  unfold fieldSecond
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ ha hb).2
  nlinarith

/-- The simple field upper bound used once all arcs are active. -/
theorem fieldSecond_lt_two_div_sq (t : ℝ) (ht : 0 < t) :
    fieldSecond t < 2 / t^2 := by
  have ha : 0 < t^2 + 1 := by positivity
  have hb : 0 < t^2 := sq_pos_of_pos ht
  have hc : 0 < (5/4 : ℝ) / (t^2 + 1/64) := by positivity
  have hfrac : 2 / (t^2 + 1) < 2 / t^2 := by
    apply (div_lt_div_iff₀ ha hb).2
    nlinarith
  unfold fieldSecond
  linarith

/-- Abstract arithmetic spine. `A` is the sum of the weighted positive
arc-curvature terms.  Its lower bound in the large region is an explicit
analytic/algebraic premise here, not an admitted proof. -/
theorem field_sub_four_arcs_neg (t A : ℝ) (ht : 0 < t)
    (hA : 0 ≤ A)
    (hlarge : 13/8 ≤ t^2 → (3/4 : ℝ) / t^2 ≤ A) :
    fieldSecond t - 4*A < 0 := by
  by_cases hsmall : t^2 < 13/8
  · have hf := fieldSecond_neg_of_small t hsmall
    linarith
  · have hf := fieldSecond_lt_two_div_sq t ht
    have ha := hlarge (le_of_not_gt hsmall)
    have hr : 0 < (1 : ℝ) / t^2 := by positivity
    simp only [div_eq_mul_inv, one_mul] at hf ha hr
    linarith

/-- The ten-arc curvature lower bound follows from the pointwise summand
comparison, nonnegative frozen masses, and the actual exact mass sum. -/
theorem weighted_arc_curvature_lower (t : ℝ) (q : Fin 10 → ℝ)
    (hq : ∀ j, 1 / t^2 ≤ q j) :
    (3/4 : ℝ) / t^2 ≤
      ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * q j := by
  have hsum :
      (∑ j : Fin 10, MoEnergyAmend.comparisonMass j * (1 / t^2)) ≤
      ∑ j : Fin 10, MoEnergyAmend.comparisonMass j * q j := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hq j)
      (H1TrialConstant.comparison_data_nonnegative j).1
  have heq :
      (∑ j : Fin 10, MoEnergyAmend.comparisonMass j * (1 / t^2)) =
        (3/4 : ℝ) / t^2 := by
    rw [← Finset.sum_mul, MoEnergyAmend.comparisonMass_sum]
    ring
  rw [heq] at hsum
  exact hsum

end
end KTheta.H1ConcavityArithmetic
