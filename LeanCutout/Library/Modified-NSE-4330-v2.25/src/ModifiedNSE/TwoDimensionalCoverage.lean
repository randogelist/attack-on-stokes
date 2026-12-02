import ModifiedNSE.Action
import ModifiedNSE.CoefficientCriterion

/-! Weighted Fourier coefficients on the two-dimensional unit torus. -/

set_option autoImplicit false

namespace ModifiedNSE.TwoDimensional
noncomputable section

open AllDimensions CoefficientCriterion MeasureTheory
open scoped BigOperators ENNReal

variable {ν : ℝ}

/-- Energy dissipation and Bessel's inequality bound the integrated weighted
coefficient sum at each cutoff, uniformly in the cutoff and the time horizon. -/
theorem weighted_action_le_initial_energy (hν : 0 < ν) (a : PeriodicDatum 2)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    (∫⁻ t in Set.Icc (0 : ℝ) H,
      (ENNReal.ofReal (∑ k ∈ unitModes 2 N, ∑ i : Fin 2,
        Complex.normSq (weightedCoeff (g.coeff N t) k i))) ^ 2) ≤
      ENNReal.ofReal ((∫ x, ‖a.val x‖ ^ 2) ^ 2 / (4 * ν)) := by
  simp only [normSq_weightedCoeff]
  change Integrated.budget (Periodic.cutoffCharge g) H N ≤ _
  apply (cutoff_budget_le_energy_drop g hν N H hH).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (kineticEnergy_nonneg N _) (InitialEnergy.kineticEnergy_coeff_le a.property N) 2)

/-- On one compact window, the analytic comparison promotes the finite action
to a bound uniform in time along arbitrarily large cutoffs. -/
theorem boundedOn_of_comparison (hν : 0 < ν) (a : PeriodicDatum 2)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val))
    {u : Physical.Velocity 2} {τ : ℝ≥0∞}
    (estimates : Periodic.Estimates u τ) (approx : Periodic.Approximation g u τ)
    (H : ℝ) (hH : 0 ≤ H) :
    BoundedOn (unitModes 2) g.coeff H := by
  have before := (Periodic.budgetLimit_lt_top_iff_before g estimates approx H hH).mp
    ((torus_two_action_bound hν a g H hH).trans_lt ENNReal.ofReal_lt_top)
  have peak := (WindowComparison.peak_lt_top_iff_before
    (Periodic.comparisonInputs g estimates approx) H hH).mpr before
  exact (boundedOn_iff (unitModes 2) g.coeff H).mpr
    ((cofinalPeakBound_iff_liminf_lt_top (modes := unitModes 2) (c := g.coeff) H).mpr peak)

/-- Under the per-datum analytic inputs, every admissible periodic datum in
dimension two belongs to the multiplier class on every finite window. -/
theorem boundedOn_class_eq_univ (hν : 0 < ν)
    (pp : ∀ a : PeriodicDatum 2, PeriodicInputs ν a) :
    {a : PeriodicDatum 2 | ∀ H : ℝ, 0 ≤ H →
      BoundedOn (unitModes 2) (pp a).tower.coeff H} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a H hH
  exact boundedOn_of_comparison hν a (pp a).tower (pp a).estimates (pp a).approximation H hH

end
end ModifiedNSE.TwoDimensional
