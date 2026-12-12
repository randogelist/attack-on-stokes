import KTheta6N.Spine.MoEnergyAmend

/-!
Finite arithmetic for the frozen R5 smoothing target. This candidate uses the
actual comparison-atom data; it is not a proof of the potential bound, the
smoothing hypothesis, or irrationality. It has not been compiled or audited.
-/

open scoped BigOperators

namespace KTheta.H1TrialConstant
noncomputable section

set_option maxRecDepth 4096 in
/-- Exact reciprocal-radius weighted sum for the actual ten comparison atoms. -/
theorem reciprocal_radius_sum :
    (∑ j : Fin 10, MoEnergyAmend.comparisonMass j /
      MoEnergyAmend.comparisonRadius j) = (80402387 / 39816000 : ℝ) := by
  norm_num [MoEnergyAmend.comparisonMass, MoEnergyAmend.comparisonRadius,
    Frontier.Arch.masses, Frontier.Arch.radii, Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
/-- Positivity assumptions used when these atoms enter the potential bound. -/
theorem comparison_data_nonnegative (j : Fin 10) :
    0 ≤ MoEnergyAmend.comparisonMass j ∧
      0 < MoEnergyAmend.comparisonRadius j := by
  fin_cases j <;>
    norm_num [MoEnergyAmend.comparisonMass, MoEnergyAmend.comparisonRadius,
      Frontier.Arch.masses, Frontier.Arch.radii]

/-- Numerical budget for the proposed cross-interaction estimate.  This does
not establish that such an estimate holds for the analytic potential. -/
theorem proposed_cross_constant_lt :
    2 * Real.sqrt 2 * (∑ j : Fin 10, MoEnergyAmend.comparisonMass j /
      MoEnergyAmend.comparisonRadius j) < (19 / 3 : ℝ) := by
  rw [reciprocal_radius_sum]
  have hs : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith

/-- Exact arithmetic connecting the proposed C to R5's linear allowance. -/
theorem linear_allowance_at_proposed_C (n : ℝ) :
    6*n*(4*(19/6 : ℝ)+6) = 112*n := by
  ring

end
end KTheta.H1TrialConstant
