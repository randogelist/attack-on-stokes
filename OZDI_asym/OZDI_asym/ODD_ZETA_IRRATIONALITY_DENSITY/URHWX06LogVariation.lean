import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Probes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Variation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation of the inverse probe

Past the cutoff the derivative of the real interpolation, multiplied by
the square root of the argument, costs at most twice the sixteenth power
of its logarithm. The mean value theorem then gives the step estimate.
The finite initial replacement is handled by `variation_of_eventual_steps`.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter

private def logProbe (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt x * (w (Real.log x))⁻¹

private theorem log_pow_sixteen {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^16 ≤ x ^ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((16 : ℕ) : ℝ) hε).eventuallyLE
  filter_upwards [hl, eventually_gt_atTop (0 : ℝ)] with x h hx
  change ‖(Real.log x) ^ ((16 : ℕ) : ℝ)‖ ≤ ‖x ^ ε‖ at h
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hx.le ε), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

variable {w : ℝ → ℝ}

private theorem logProbe_deriv
    (h : ∀ y : ℝ, 6 ≤ y → ∃ d : ℝ, HasDerivAt (fun z => (w z)⁻¹) d y ∧
      |(w y)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16)
    {x : ℝ} (hx : 0 < x) (hl : 6 ≤ Real.log x) :
    DifferentiableAt ℝ (logProbe w) x ∧
      |deriv (logProbe w) x| * Real.sqrt x ≤ 2 * (Real.log x)^16 := by
  obtain ⟨d, hd, hv, hd'⟩ := h (Real.log x) hl
  have hg : HasDerivAt (fun t => (w (Real.log t))⁻¹) (d * x⁻¹) x :=
    hd.comp x (Real.hasDerivAt_log hx.ne')
  have hf : HasDerivAt (logProbe w)
      (1 / (2 * Real.sqrt x) * (w (Real.log x))⁻¹ + Real.sqrt x * (d * x⁻¹)) x :=
    (Real.hasDerivAt_sqrt hx.ne').mul hg
  refine ⟨hf.differentiableAt, ?_⟩
  have hs := Real.sqrt_pos.mpr hx
  have h₁ (v : ℝ) : 1 / (2 * Real.sqrt x) * v * Real.sqrt x = v / 2 := by
    field_simp [hs.ne'] <;> ring
  have h₂ : Real.sqrt x * (d * x⁻¹) * Real.sqrt x = d := by
    calc
      _ = d * ((Real.sqrt x)^2 * x⁻¹) := by ring
      _ = d := by rw [Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne', mul_one]
  have he : deriv (logProbe w) x * Real.sqrt x = (w (Real.log x))⁻¹ / 2 + d := by
    rw [hf.deriv, add_mul, h₁, h₂]
  have hv' : |(w (Real.log x))⁻¹ / 2| ≤ (Real.log x)^16 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith only [hv, abs_nonneg ((w (Real.log x))⁻¹)]
  rw [← abs_of_pos hs, ← abs_mul, he, two_mul]
  exact (abs_add_le _ _).trans (add_le_add hv' hd')

private theorem logProbe_step
    (h : ∀ y : ℝ, 6 ≤ y → ∃ d : ℝ, HasDerivAt (fun z => (w z)⁻¹) d y ∧
      |(w y)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16)
    {a ε : ℝ} (ha : 1 ≤ a) (hl : 6 ≤ Real.log a) (hε : 0 < ε)
    (hp : ∀ x : ℝ, a ≤ x → (Real.log x)^16 ≤ x ^ ε) :
    |logProbe w (a+1) - logProbe w a| ≤ 4 * (a+1) ^ ε / Real.sqrt (a+1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hd (x : ℝ) (hx : a ≤ x) :=
    logProbe_deriv h (ha0.trans_le hx) (hl.trans (Real.log_le_log ha0 hx))
  have hc : ContinuousOn (logProbe w) (Set.Icc a (a+1)) :=
    fun x hx => (hd x hx.1).1.continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ (logProbe w) (Set.Ioo a (a+1)) :=
    fun x hx => (hd x hx.1.le).1.differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (logProbe w) (lt_add_one a) hc hf
  rw [add_sub_cancel_left, div_one] at he
  have hx0 : 0 < x := ha0.trans hx.1
  have hs : Real.sqrt (a+1) ≤ 2 * Real.sqrt x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0.le]
    linarith only [ha, hx.1]
  have hpow : (Real.log x)^16 ≤ (a+1) ^ ε :=
    (hp x hx.1.le).trans (Real.rpow_le_rpow hx0.le hx.2.le hε.le)
  rw [← he, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < a + 1))]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ |deriv (logProbe w) x| * (2 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = 2 * (|deriv (logProbe w) x| * Real.sqrt x) := by ring
    _ ≤ 2 * (2 * (a+1) ^ ε) :=
      mul_le_mul_of_nonneg_left ((hd x hx.1.le).2.trans
        (mul_le_mul_of_nonneg_left hpow h2)) h2
    _ = _ := by ring

/-- Polynomial control in log coordinates suffices at every positive exponent. -/
theorem variation_inverseProbe
    (h : ∀ y : ℝ, 6 ≤ y → ∃ d : ℝ, HasDerivAt (fun z => (w z)⁻¹) d y ∧
      |(w y)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16) :
    Variation (inverseProbe w) := by
  apply variation_of_eventual_steps
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (log_pow_sixteen hε)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop R,
    hl.eventually_ge_atTop 6] with n hn hnR hlog
  have hlog' : 6 ≤ Real.log ((n : ℝ) + 1) :=
    hlog.trans (Real.log_le_log (zero_lt_one.trans_le hn) (le_add_of_nonneg_right zero_le_one))
  simp only [inverseProbe, Nat.cast_add, Nat.cast_one, if_pos hlog', if_pos hlog]
  simpa only [logProbe, div_eq_mul_inv] using
    logProbe_step h hn hlog hε (fun x hx => hR x (hnR.trans hx))

#print axioms variation_inverseProbe

end Secondgen.Admission.OddURH.WX06

end
