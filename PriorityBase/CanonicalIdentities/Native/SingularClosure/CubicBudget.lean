import SingularClosure.LinearBudget

/-!
# A cubic differential inequality controlled by a square budget

The cubic production term acts as linear growth with coefficient `κ * y²`.
The square budget therefore bounds the accumulated coefficient, while the
linear estimate controls the energy together with its integrated dissipation.
-/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace SingularClosure

private theorem cubic_rate_as_linear {rate κ y : ℝ} (h : rate ≤ κ * y ^ 3) :
    rate ≤ (κ * y ^ 2) * y := by
  rwa [mul_assoc, ← pow_succ]

/-- The integrating factor is antitone, including the endpoints.

The derivative bound is needed only in the open time interval.  No
derivative at the initial or terminal time is imposed. -/
theorem cubic_dissipation_integrating_factor_antitone
    {y z d : ℝ → ℝ} {ν κ T : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hκ : 0 ≤ κ)
    (hy : ContinuousOn y (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (d t) t)
    (hcubic : ∀ t ∈ Ioo 0 T, d t + ν * (z t) ^ 2 ≤ κ * (y t) ^ 3) :
    AntitoneOn
      (fun t : ℝ =>
        (y t + ν * ∫ s in (0 : ℝ)..t, (z s) ^ 2) *
          Real.exp ((-κ) * ∫ s in (0 : ℝ)..t, (y s) ^ 2))
      (Icc 0 T) := by
  have h := linear_dissipation_integrating_factor_antitone
    (a := fun t => κ * (y t) ^ 2) hT hν hy hz (continuousOn_const.mul (hy.pow 2))
    (fun t _ => mul_nonneg hκ (sq_nonneg (y t))) hderiv
    (fun t ht => cubic_rate_as_linear (hcubic t ht))
  simpa only [intervalIntegral.integral_const_mul, neg_mul] using h

-- Keep the named budget and derivative continuity assumptions of the public interface.
set_option linter.unusedVariables false in
/-- Endpoint 6, with an explicit initial upper bound `y₀`.

All analytic hypotheses concern the finite interval `[0,T]`.  The
continuity of `d` is retained in this endpoint's signature for the C¹
Galerkin interface, although the integrating-factor proof needs only the
stated pointwise derivative and differential inequality.

For the NSE application, `y = ‖∇u_N‖₂²`, `z = ‖Δu_N‖₂`, and
`κ = C / ν³`.  Thus `M` is exactly the square budget `∫ y²`.
-/
theorem CUBIC_ENERGY_OF_SQUARE_BUDGET
    {y z d : ℝ → ℝ} {ν κ T M y₀ : ℝ}
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hy : ContinuousOn y (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hd : ContinuousOn d (Icc 0 T))
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (h_initial : y 0 ≤ y₀)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (d t) t)
    (hcubic : ∀ t ∈ Ioo 0 T, d t + ν * (z t) ^ 2 ≤ κ * (y t) ^ 3)
    (hbudget : (∫ s in (0 : ℝ)..T, (y s) ^ 2) ≤ M) :
    ∀ t ∈ Icc 0 T,
      y t + ν * (∫ s in (0 : ℝ)..t, (z s) ^ 2) ≤ y₀ * Real.exp (κ * M) := by
  apply LINEAR_ENERGY_OF_COEFFICIENT_BUDGET (a := fun t => κ * (y t) ^ 2)
    hν.le hT hy hz (continuousOn_const.mul (hy.pow 2)) hy_nonneg
    (fun t _ => mul_nonneg hκ (sq_nonneg (y t))) h_initial hderiv
    (fun t ht => cubic_rate_as_linear (hcubic t ht))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbudget hκ

/-- The exact-initial-value form, with no separate initial constant. -/
theorem CUBIC_ENERGY_OF_SQUARE_BUDGET_EXACT_INITIAL
    {y z d : ℝ → ℝ} {ν κ T M : ℝ}
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hy : ContinuousOn y (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hd : ContinuousOn d (Icc 0 T))
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt y (d t) t)
    (hcubic : ∀ t ∈ Ioo 0 T, d t + ν * (z t) ^ 2 ≤ κ * (y t) ^ 3)
    (hbudget : (∫ s in (0 : ℝ)..T, (y s) ^ 2) ≤ M) :
    ∀ t ∈ Icc 0 T,
      y t + ν * (∫ s in (0 : ℝ)..t, (z s) ^ 2) ≤ y 0 * Real.exp (κ * M) := by
  exact CUBIC_ENERGY_OF_SQUARE_BUDGET hν hκ hT hM hy hz hd hy_nonneg
    le_rfl hderiv hcubic hbudget

end SingularClosure
