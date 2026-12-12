import OddZeta.Uniform10r3.Spine.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The radial logarithm series for the reciprocal Vandermonde estimate. -/
noncomputable section
namespace UniformOddZeta.Fourier

def diskChord (ρ θ : ℝ) : ℝ :=
  ‖1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖

/-- At zero the weight is zero by the field convention for division by zero. -/
def radialWeight (ρ : ℝ) (n : ℕ) : ℝ := ρ ^ n / (n : ℝ)

theorem chord_series (ρ θ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => radialWeight ρ n * Real.cos ((n : ℝ) * θ))
      (-Real.log (diskChord ρ θ)) := by
  let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have ht (n : ℕ) :
      z ^ n / (n : ℂ) = (radialWeight ρ n : ℂ) *
        Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    unfold z radialWeight
    rw [mul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc (n : ℂ), Complex.exp_nat_mul]
    ring
  have hr (n : ℕ) :
      (z ^ n / (n : ℂ)).re = radialWeight ρ n * Real.cos ((n : ℝ) * θ) := by
    rw [ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [hr, Complex.neg_re, Complex.log_re] at hs
  exact hs

theorem weight_series (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (radialWeight ρ) (-Real.log (1 - ρ)) := by
  have hz : diskChord ρ 0 = 1 - ρ := by
    unfold diskChord
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
  simpa only [mul_zero, Real.cos_zero, mul_one, hz] using chord_series ρ 0 h0 h1

end UniformOddZeta.Fourier
