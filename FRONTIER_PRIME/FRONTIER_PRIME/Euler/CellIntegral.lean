import FRONTIER_PRIME.Euler.LogCells
import FRONTIER_PRIME.ExpandedBoundary

/-! A single equality with the unfolded integral suffices at each x ≥ 2.
Nonvanishing of the right-hand side forces integrability. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField
set_option autoImplicit false

theorem dedekindMoment_ne {K : Type} [Field K] [NumberField K]
    (F : DedekindContinuation K) (r c : ℕ) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    dedekindMoment K r c δ x ≠ 0 := by
  have hh : 1 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have h := continuation_nonzero_right K F hh
  rw [F.euler_agreement _ hh] at h
  have h1 : 0 < (x : ℂ).re := zero_lt_one.trans hh
  have h2 : 0 < ((x : ℂ) / 2).re := by
    rw [Complex.div_ofNat_re]
    exact half_pos h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h2)))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h1))) h

theorem integrable_of_cell_sum {K : Type} [Field K] [NumberField K]
    (F : DedekindContinuation K) (r c : ℕ) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℝ)
    (hu : (∫ w, f w ∂μ) = ∑' I : Ideal (𝓞 K), logCell r c δ (Ideal.absNorm I) x) :
    Integrable f μ ∧ ((∫ w, f w ∂μ : ℝ) : ℂ) = dedekindMoment K r c δ x := by
  have he : ((∫ w, f w ∂μ : ℝ) : ℂ) = dedekindMoment K r c δ x := by
    rw [hu, Complex.ofReal_tsum]
    exact (log_cell_sum K r c δ hx).tsum_eq
  refine ⟨?_,he⟩
  by_contra hn
  rw [integral_undef hn, Complex.ofReal_zero] at he
  exact dedekindMoment_ne F r c δ hx he.symm

end FrontierPrime.Expanded
