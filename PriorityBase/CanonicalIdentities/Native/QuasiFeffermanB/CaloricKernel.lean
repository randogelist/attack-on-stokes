import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! Half-line heat integrals and the finite caloric quadratic form. -/

set_option autoImplicit false
open Set MeasureTheory Filter
open scoped BigOperators Topology

namespace QuasiFeffermanB
noncomputable section

/-- At positive rate the increasing primitive starts at −1/r and tends to zero.
Its derivative therefore has total mass 1/r on the positive half-line. -/
private theorem heat_rate_mass (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Real.exp (-r * t)) = 1 / r := by
  let primitive (t : ℝ) := Real.exp (-r * t) / (-r)
  have hd (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt primitive (Real.exp (-r * t)) t := by
    have hc : HasDerivAt (fun s : ℝ => -r * s) (-r) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-r)
    simpa only [primitive, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hr.ne')] using
      hc.exp.div_const (-r)
  have hl : Tendsto primitive atTop (𝓝 0) := by
    have scaled : Tendsto (fun t : ℝ => r * t) atTop atTop := tendsto_id.const_mul_atTop hr
    simpa only [primitive, Function.comp_def, neg_mul, zero_div] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled).div_const (-r)
  have hp (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : 0 ≤ Real.exp (-r * t) := (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  simpa only [primitive, mul_zero, Real.exp_zero, zero_sub, div_neg, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl

private theorem heat_product (ν κ η t : ℝ) :
    Real.exp (-ν * κ ^ 2 * t) * Real.exp (-ν * η ^ 2 * t) =
      Real.exp (-(ν * (κ ^ 2 + η ^ 2)) * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The two frequencies contribute their combined decay rate. -/
theorem HEAT_PAIR_INTEGRAL
    (ν κ η : ℝ) (hν : 0 < ν) (hfreq : 0 < κ ^ 2 + η ^ 2) :
    (∫ t : ℝ in Ioi 0,
      Real.exp (-ν * κ ^ 2 * t) * Real.exp (-ν * η ^ 2 * t)) =
      1 / (ν * (κ ^ 2 + η ^ 2)) := by
  simp_rw [heat_product]
  exact (heat_rate_mass _ (mul_pos hν hfreq)).2

/-- Integrability holds as soon as the combined rate is positive. -/
theorem HEAT_PAIR_INTEGRABLE
    (ν κ η : ℝ) (hν : 0 < ν) (hfreq : 0 < κ ^ 2 + η ^ 2) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-ν * κ ^ 2 * t) * Real.exp (-ν * η ^ 2 * t)) (Ioi 0) := by
  simp_rw [heat_product]
  exact (heat_rate_mass _ (mul_pos hν hfreq)).1

/-- Pairing a single differentiated mode with itself cancels its squared frequency. -/
theorem HEAT_MULTIPLIER_SQUARE_INTEGRAL
    (ν κ : ℝ) (hν : 0 < ν) (hκ : 0 < κ) :
    (∫ t : ℝ in Ioi 0, (κ * Real.exp (-ν * κ ^ 2 * t)) ^ 2) = 1 / (2 * ν) := by
  have hsq := sq_pos_of_pos hκ
  have hsum := add_pos hsq hsq
  calc
    (∫ t : ℝ in Ioi 0, (κ * Real.exp (-ν * κ ^ 2 * t)) ^ 2) =
        κ ^ 2 * ∫ t : ℝ in Ioi 0, Real.exp (-ν * κ ^ 2 * t) * Real.exp (-ν * κ ^ 2 * t) := by
      simp only [mul_pow, pow_two (Real.exp _), integral_const_mul]
    _ = κ ^ 2 / (ν * (κ ^ 2 + κ ^ 2)) := by
      rw [HEAT_PAIR_INTEGRAL ν κ κ hν hsum, mul_one_div]
    _ = 1 / (2 * ν) := by
      apply (div_eq_div_iff (mul_pos hν hsum).ne' (mul_pos zero_lt_two hν).ne').mpr
      ring

/-- Finite scalar heat-orbit ℓ¹ expression; Euclidean Fourier coefficient
magnitudes are the intended nonnegative weights. -/
def finiteHeatSum {ι : Type*} (s : Finset ι) (κ a : ι → ℝ) (ν t : ℝ) : ℝ :=
  ∑ i ∈ s, a i * Real.exp (-ν * κ i ^ 2 * t)

/-- Finite caloric quadratic form before taking an infinite Fourier limit. -/
def finiteCaloricQuadratic {ι : Type*} (s : Finset ι) (κ a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (a i * a j) / (κ i ^ 2 + κ j ^ 2)

theorem finiteCaloricQuadratic_nonneg
    {ι : Type*} (s : Finset ι) (κ a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ finiteCaloricQuadratic s κ a := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact div_nonneg (mul_nonneg (ha i hi) (ha j hj))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Expand the square over the finite ordered mode pairs. The same integrable
entries justify termwise integration and compute its exact value. -/
private theorem finite_heat_mass {ι : Type*} (s : Finset ι) (κ a : ι → ℝ)
    (ν : ℝ) (hν : 0 < ν) (hκ : ∀ i ∈ s, 0 < κ i) :
    IntegrableOn (fun t : ℝ => finiteHeatSum s κ a ν t ^ 2) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, finiteHeatSum s κ a ν t ^ 2) = finiteCaloricQuadratic s κ a / ν := by
  let rate (p : ι × ι) := ν * (κ p.1 ^ 2 + κ p.2 ^ 2)
  let entry (p : ι × ι) (t : ℝ) := (a p.1 * a p.2) * Real.exp (-rate p * t)
  have positive (p : ι × ι) (hp : p ∈ (s ×ˢ s)) : 0 < rate p := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact mul_pos hν (add_pos (sq_pos_of_pos (hκ _ hi)) (sq_pos_of_pos (hκ _ hj)))
  have integrable (p : ι × ι) (hp : p ∈ (s ×ˢ s)) : IntegrableOn (entry p) (Ioi 0) :=
    (heat_rate_mass (rate p) (positive p hp)).1.const_mul _
  have expand (t : ℝ) : finiteHeatSum s κ a ν t ^ 2 = ∑ p ∈ (s ×ˢ s), entry p t := by
    unfold finiteHeatSum
    rw [pow_two, Finset.sum_mul, Finset.sum_product s s (fun p => entry p t)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [entry, rate]
    rw [← heat_product]
    ring
  simp_rw [expand]
  refine ⟨integrable_finsetSum _ integrable, ?_⟩
  rw [integral_finsetSum _ integrable]
  calc
    (∑ p ∈ (s ×ˢ s), ∫ t : ℝ in Ioi 0, entry p t) =
        ∑ p ∈ (s ×ˢ s), (a p.1 * a p.2 / (κ p.1 ^ 2 + κ p.2 ^ 2)) / ν := by
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only [entry]
      rw [integral_const_mul, (heat_rate_mass (rate p) (positive p hp)).2, mul_one_div, div_div]
      dsimp only [rate]
      rw [mul_comm ν]
    _ = finiteCaloricQuadratic s κ a / ν := by
      rw [← Finset.sum_div, Finset.sum_product]
      rfl

/-- Squared finite heat sums are integrable over all positive times. -/
theorem FINITE_HEAT_SQUARE_INTEGRABLE
    {ι : Type*} (s : Finset ι) (κ a : ι → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hκ : ∀ i ∈ s, 0 < κ i) :
    IntegrableOn (fun t : ℝ => finiteHeatSum s κ a ν t ^ 2) (Ioi 0) := by
  exact (finite_heat_mass s κ a ν hν hκ).1

/-- The half-line heat action equals the finite resolvent form divided by viscosity. -/
theorem FINITE_HEAT_SQUARE_INTEGRAL
    {ι : Type*} (s : Finset ι) (κ a : ι → ℝ) (ν : ℝ) (hν : 0 < ν)
    (hκ : ∀ i ∈ s, 0 < κ i) :
    (∫ t : ℝ in Ioi 0, finiteHeatSum s κ a ν t ^ 2) =
      finiteCaloricQuadratic s κ a / ν := by
  exact (finite_heat_mass s κ a ν hν hκ).2

end
end QuasiFeffermanB
