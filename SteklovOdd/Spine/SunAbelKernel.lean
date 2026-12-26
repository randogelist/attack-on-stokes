import Spine.SunKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The Abel regularization of the Dirichlet logarithmic kernel is positive
on the upper semicircle. Its boundary value is only needed off the diagonal. -/

namespace SteklovOdd

open Set Filter Topology

noncomputable def sunAbelRadius (r t : ℝ) : ℝ :=
  ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖

noncomputable def sunAbelD (r x y : ℝ) : ℝ :=
  Real.log (sunAbelRadius r (x+y)) - Real.log (sunAbelRadius r (x-y))

private theorem sunAbelRadius_sq {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    sunAbelRadius r t ^ 2 = 1 + r^2 - 2 * (r * Real.cos t) := by
  unfold sunAbelRadius
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one,
    one_mul, Complex.conj_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem sunAbelRadius_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < sunAbelRadius r t := by
  unfold sunAbelRadius
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  change ‖(1 : ℂ)‖ = ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ at hn
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hr.1.le,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  exact hr.2.ne hn.symm

theorem sunAbelD_nonneg {r x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hy : y ∈ Ioo (0 : ℝ) Real.pi) :
    0 ≤ sunAbelD r x y := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (sunAbelRadius_pos hr _)
  have hs := mul_pos hr.1 (mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2))
  have hs' : sunAbelRadius r (x-y) ^ 2 ≤ sunAbelRadius r (x+y) ^ 2 := by
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_sub, Real.cos_add]
    linarith only [hs]
  exact (sq_le_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp hs'

theorem sunAbelD_measurable (r : ℝ) :
    Measurable (fun p : ℝ × ℝ => sunAbelD r p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × ℝ => sunAbelRadius r (p.1+p.2)) := by
    unfold sunAbelRadius
    fun_prop
  have hm : Continuous (fun p : ℝ × ℝ => sunAbelRadius r (p.1-p.2)) := by
    unfold sunAbelRadius
    fun_prop
  exact hp.measurable.log.sub hm.measurable.log

private theorem sunAbelRadius_one (t : ℝ) :
    sunAbelRadius 1 t = 2 * |Real.sin (t/2)| := by
  unfold sunAbelRadius
  rw [Complex.ofReal_one, one_mul, norm_sub_rev, mul_comm (t : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]

theorem sunAbelD_tendsto {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) Real.pi) (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    Tendsto (fun r => sunAbelD r x y) (𝓝[<] (1 : ℝ)) (𝓝 (sunD x y)) := by
  obtain ⟨hx₀, hxπ⟩ := hx
  obtain ⟨hy₀, hyπ⟩ := hy
  have hp : 0 < Real.sin ((x+y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : 0 < |Real.sin ((x-y)/2)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
      exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have he : sunAbelD 1 x y = sunD x y := by
    rw [sunAbelD, sunAbelRadius_one, sunAbelRadius_one, abs_of_pos hp,
      Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hn.ne',
      sunD, Real.log_div hp.ne' hn.ne']
    ring
  have hc (t : ℝ) : Continuous (fun r => sunAbelRadius r t) := by
    unfold sunAbelRadius
    fun_prop
  have h₁ : sunAbelRadius 1 (x+y) ≠ 0 := by
    rw [sunAbelRadius_one, abs_of_pos hp]
    exact (mul_pos zero_lt_two hp).ne'
  have h₂ : sunAbelRadius 1 (x-y) ≠ 0 := by
    rw [sunAbelRadius_one]
    exact (mul_pos zero_lt_two hn).ne'
  have ht : ContinuousAt (fun r => sunAbelD r x y) 1 :=
    ((hc (x+y)).continuousAt.log h₁).sub ((hc (x-y)).continuousAt.log h₂)
  rw [← he]
  exact ht.continuousWithinAt

private theorem sunAbel_term (r t : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n / (n : ℂ)).re =
      r^n / (n : ℝ) * Real.cos ((n : ℝ) * t) := by
  have he : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n / (n : ℂ) =
      ((r^n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I) / ((n : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc]
  rw [he, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

private theorem sunAbel_cos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun i : ℕ => r^(i+1) / ((i+1 : ℕ) : ℝ) *
      Real.cos (((i+1 : ℕ) : ℝ) * t)) (-Real.log (sunAbelRadius r t)) := by
  have hn : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hn)
  rw [Complex.neg_re, Complex.log_re] at hs
  have he (i : ℕ) := sunAbel_term r t (i+1)
  simp only [Nat.cast_add, Nat.cast_one] at he ⊢
  simp only [he] at hs
  exact hs

theorem sunAbelD_hasSum {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    HasSum (fun i : ℕ => 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) *
      Real.sin (((i+1 : ℕ) : ℝ) * x) * Real.sin (((i+1 : ℕ) : ℝ) * y))
      (sunAbelD r x y) := by
  have hs := (sunAbel_cos hr (x-y)).sub (sunAbel_cos hr (x+y))
  rw [neg_sub_neg] at hs
  unfold sunAbelD
  convert! hs using 1
  funext i
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

#print axioms sunAbelD_nonneg
#print axioms sunAbelD_tendsto
#print axioms sunAbelD_hasSum

end SteklovOdd
