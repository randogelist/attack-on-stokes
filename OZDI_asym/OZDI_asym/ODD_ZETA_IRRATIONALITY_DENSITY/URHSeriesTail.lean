import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReadout
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A normalized Dirichlet series at the odd anchors

The coefficient of index one disappears under differentiation. The
coefficient limit at index two gives enough decay to absorb the anchor.
Only convergence at one point and normalization at index one are used.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

private theorem affine_div_two_cpow :
    Tendsto (fun x : ℝ => ((x : ℂ) - 1/2) / (2 : ℂ) ^ (x : ℂ)) atTop (𝓝 0) := by
  have hr (u : ℝ) : Tendsto (fun x : ℝ => x ^ u / (2 : ℝ) ^ x) atTop (𝓝 0) := by
    simpa only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv,
      neg_mul, Real.exp_neg] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero u (Real.log 2)
        (Real.log_pos (by norm_num))
  have ha : Tendsto (fun x : ℝ => (x - 1/2) / (2 : ℝ) ^ x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_zero, sub_div, ← mul_div_assoc, mul_one,
      mul_zero, sub_zero] using (hr 1).sub ((hr 0).const_mul ((1 : ℝ) / 2))
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat,
    Complex.ofReal_zero] using ha.ofReal

private theorem weighted_logMul_limit {g : ℕ → ℂ}
    (ha : LSeries.abscissaOfAbsConv g < ⊤) :
    Tendsto (fun x : ℝ => ((x : ℂ) - 1/2) * LSeries (LSeries.logMul g) x)
      atTop (𝓝 0) := by
  have h₀ : ∀ m ≤ (1 : ℕ), LSeries.logMul g m = 0 := by
    intro m hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [LSeries.logMul]
  have hab : LSeries.abscissaOfAbsConv (LSeries.logMul g) < ⊤ := by
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact ha
  have hs : Tendsto (fun x : ℝ => (2 : ℂ) ^ (x : ℂ) * LSeries (LSeries.logMul g) x)
      atTop (𝓝 (LSeries.logMul g 2)) := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using LSeries.tendsto_cpow_mul_atTop h₀ hab
  have ht := affine_div_two_cpow.mul hs
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards with x
  have hp : (2 : ℂ) ^ (x : ℂ) ≠ 0 := by simp [Complex.cpow_ne_zero_iff]
  rw [← mul_assoc, div_mul_cancel₀ _ hp]

theorem log_derivative_real_tendsto {g : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable g s) (h1 : g 1 = 1) :
    Tendsto (fun x : ℝ => ((x : ℂ) - 1/2) *
      (deriv (LSeries g) (x : ℂ) / LSeries g (x : ℂ))) atTop (𝓝 0) := by
  have hab : LSeries.abscissaOfAbsConv g < ⊤ :=
    ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hg : Tendsto (fun x : ℝ => LSeries g x) atTop (𝓝 1) := by
    simpa only [h1] using LSeries.tendsto_atTop hab
  have ht := (weighted_logMul_limit hab).neg.div hg one_ne_zero
  rw [neg_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop s.re] with x hx
  have hright : LSeries.abscissaOfAbsConv g < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    exact ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx)
  rw [Pi.div_apply, LSeries_deriv hright, ← mul_div_assoc, mul_neg]

theorem odd_log_derivative_tendsto {g : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable g s) (h1 : g 1 = 1) :
    Tendsto (fun j : ℕ => (oddAnchor j : ℂ) *
      (deriv (LSeries g) ((oddAnchor j : ℂ) + 1/2) /
        LSeries g ((oddAnchor j : ℂ) + 1/2))) atTop (𝓝 0) := by
  have hx : Tendsto (fun j => oddAnchor j + (1/2 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (f := oddAnchor)
      (fun _ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1/2)) oddAnchor_grows
  simpa only [Function.comp_def, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, add_sub_cancel_right] using
    (log_derivative_real_tendsto ha h1).comp hx

#print axioms log_derivative_real_tendsto
#print axioms odd_log_derivative_tendsto

end Secondgen.Admission.OddURH

end
