import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The cutoff rate on the boundary path used for prime-power reconstruction. -/

noncomputable section

open Filter Topology MeasureTheory

namespace AHVR.PrimeReconstruction

/-- The exponent loss permitted by partial summation at the moving abscissa. -/
def primeTailRate (k X : ℕ) : ℝ :=
  (Real.sqrt (Real.log (X : ℝ))) ^ k * Real.exp (-(Real.sqrt (Real.log (X : ℝ))))

theorem primeTailRate_nonneg (k X : ℕ) : 0 ≤ primeTailRate k X :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le

theorem sqrtLogCutoff_tendsto_atTop :
    Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem primeTailRate_tendsto_zero (k : ℕ) :
    Tendsto (primeTailRate k) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp sqrtLogCutoff_tendsto_atTop

theorem scaled_primeTailRate_tendsto_zero (C : ℝ) (k : ℕ) :
    Tendsto (fun X => C * primeTailRate k X) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := C)).mul (primeTailRate_tendsto_zero k)

/-- At positive cutoffs this is exactly the usual Dirichlet tail factor
`X^{-1/√log X}`, with no movement of limits. -/
theorem rpow_neg_inv_sqrt_log_eq {x : ℝ} (hx : 1 < x) :
    x ^ (-(Real.sqrt (Real.log x))⁻¹) = Real.exp (-Real.sqrt (Real.log x)) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hroot : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 hlog).ne'
  have hcancel : Real.log x * (Real.sqrt (Real.log x))⁻¹ = Real.sqrt (Real.log x) := calc
    _ = (Real.sqrt (Real.log x)) ^ 2 * (Real.sqrt (Real.log x))⁻¹ :=
      congrArg (fun y : ℝ => y * (Real.sqrt (Real.log x))⁻¹) (Real.sq_sqrt hlog.le).symm
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hroot, mul_one]
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hx), mul_neg, hcancel]

/-- A uniform estimate of this size, of any fixed polynomial degree in
`√log X`, gives uniform vanishing on the specified height set. -/
theorem uniform_error_of_primeTailRate {α : Type*} (S : Set α) (err : ℕ → α → ℝ)
    (C : ℝ) (k : ℕ)
    (h : ∀ᶠ X : ℕ in atTop, ∀ t ∈ S, |err X t| ≤ C * primeTailRate k X) :
    TendstoUniformlyOn err (fun _ => 0) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h, (scaled_primeTailRate_tendsto_zero C k).eventually (gt_mem_nhds hε)]
    with X hX hsmall
  intro t ht
  simpa only [Real.dist_eq, zero_sub, abs_neg] using (hX t ht).trans_lt hsmall

/-- Finite Abel summation before taking a boundary limit. Taking `c` to be
the twisted von Mangoldt coefficient gives the actual partial prime sum in
terms of its summatory function. All cutoffs, including zero, are allowed. -/
theorem finite_dirichlet_partial_summation (c : ℕ → ℂ) (hc : c 0 = 0)
    (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∑ n ∈ Finset.range (X + 1), LSeries.term c s n) =
      (X : ℂ) ^ (-s) * (∑ n ∈ Finset.Icc 0 X, c n) -
        ∫ t in Set.Ioc (1 : ℝ) X,
          (deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t) *
            ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n := by
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) X) :
      DifferentiableAt ℝ (fun u : ℝ => (u : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
      (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs))
  have hint : MeasureTheory.IntegrableOn (deriv (fun u : ℝ => (u : ℂ) ^ (-s)))
      (Set.Ici (1 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow (s := -s) zero_lt_one
        (by simpa only [Complex.neg_re, neg_lt_zero] using hs))
  have hAbel := sum_mul_eq_sub_integral_mul₀' c hc X hdiff
    (hint.mono_set Set.Icc_subset_Ici_self)
  rw [Nat.range_succ_eq_Icc_zero]
  calc
    _ = ∑ n ∈ Finset.Icc 0 X, (n : ℂ) ^ (-s) * c n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [LSeries.term_def₀ hc, mul_comm]
    _ = _ := by simpa only [Complex.ofReal_natCast] using hAbel

end AHVR.PrimeReconstruction
