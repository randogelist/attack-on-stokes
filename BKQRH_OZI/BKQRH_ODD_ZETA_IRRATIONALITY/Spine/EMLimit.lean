import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMIntegral

/-!
# The Euler–Maclaurin approximants in the half-plane of absolute convergence

The cutoff N excludes N from the initial sum. For real part greater than one,
even the term N times N^(-w) tends to zero. This argument uses the Dirichlet
series alone and makes no assumption on the Euler–Maclaurin remainder.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

def emAt (w : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, emPower n w) +
    emPower N w * (1 / 2 + (N : ℂ) / (w-1) +
      ∑ j ∈ Finset.Icc 1 6, (emEven j : ℂ) * emRising w (2*j-1) /
        (((2*j).factorial : ℂ) * (N : ℂ) ^ (2*j-1)))

theorem emAt_sixteen (w : ℂ) : emAt w 16 = diskEM w := by
  simp only [emAt, diskEM, emCorrection, show ((16 : ℕ) : ℂ) = 16 by norm_num]

private theorem emPower_cpow_pos (w : ℂ) {n : ℕ} (hn : 0 < n) :
    emPower n w = (n : ℂ) ^ (-w) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [emPower, Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log (Nat.cast_nonneg n),
    Complex.ofReal_natCast, mul_comm]

/-- In the Dirichlet series the term at zero vanishes. The exponential
definition of emPower is used only at indices at least one. -/
private theorem em_partial_limit (w : ℂ) (hw : 1 < w.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico 1 N, emPower n w) atTop
      (𝓝 (riemannZeta w)) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) :=
    Complex.summable_one_div_nat_cpow.mpr hw
  rw [zeta_eq_tsum_one_div_nat_cpow hw]
  apply hs.hasSum.tendsto_sum_nat.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have he : (∑ n ∈ Finset.Ico 1 N, emPower n w) =
      ∑ n ∈ Finset.Ico 1 N, 1 / (n : ℂ) ^ w := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [emPower_cpow_pos w (Finset.mem_Ico.mp hn).1, Complex.cpow_neg, one_div]
  rw [he, Finset.sum_Ico_eq_sub _ hN, Finset.sum_range_one, Nat.cast_zero,
    Complex.zero_cpow hw0, div_zero, sub_zero]

private theorem em_power_limit (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => emPower N w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-w.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [emPower_cpow_pos w hN, Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re]

private theorem em_linear_limit (w : ℂ) (hw : 1 < w.re) :
    Tendsto (fun N : ℕ => emPower N w * (N : ℂ)) atTop (𝓝 0) := by
  have h : 0 < (w - 1).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr hw
  apply (em_power_limit (w - 1) h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [emPower_cpow_pos (w - 1) hN, emPower_cpow_pos w hN,
    show -(w - 1) = -w + 1 by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]

private theorem em_inverse_power_limit (a b : ℂ) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun N : ℕ => a / (b * (N : ℂ) ^ r)) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h := (hi.pow r).const_mul (a / b)
  rw [zero_pow hr.ne', mul_zero] at h
  simpa only [inv_pow, ← div_eq_mul_inv, div_div] using h

private theorem em_corrections_limit (w : ℂ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.Icc 1 6,
      (emEven j : ℂ) * emRising w (2*j-1) /
        (((2*j).factorial : ℂ) * (N : ℂ) ^ (2*j-1))) atTop (𝓝 0) := by
  have ht (j : ℕ) (hj : j ∈ Finset.Icc 1 6) :=
    em_inverse_power_limit ((emEven j : ℂ) * emRising w (2*j-1))
      ((2*j).factorial : ℂ) (2*j-1) (by have := (Finset.mem_Icc.mp hj).1; omega)
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun j N : ℕ =>
      (emEven j : ℂ) * emRising w (2*j-1) /
        (((2*j).factorial : ℂ) * (N : ℂ) ^ (2*j-1)))
      (a := fun _ : ℕ => (0 : ℂ)) (Finset.Icc 1 6) ht)

theorem emAt_limit (w : ℂ) (hw : 1 < w.re) :
    Tendsto (emAt w) atTop (𝓝 (riemannZeta w)) := by
  have hp := em_power_limit w (zero_lt_one.trans hw)
  have hlin := (em_linear_limit w hw).div_const (w - 1)
  have htail := ((hp.mul_const (1 / 2 : ℂ)).add hlin).add (hp.mul (em_corrections_limit w))
  have hfull := (em_partial_limit w hw).add htail
  simp only [zero_mul, zero_div, add_zero] at hfull
  apply hfull.congr'
  filter_upwards with N
  simp only [Pi.add_apply, Pi.mul_apply, emAt, mul_add, mul_div_assoc]

end BKQ
end
