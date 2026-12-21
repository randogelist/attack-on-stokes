import FRONTIER_PRIME.Euler.DedekindMoments
import FRONTIER_PRIME.Euler.KernelMoments

/-! Evaluation of an unfolded integral in independent logarithmic
coordinates. The zero ideal contributes zero. The doubled real-place
kernel incorporates its Jacobian before the ideal sum. -/
namespace FrontierPrime.Expanded
open MeasureTheory NumberField
set_option autoImplicit false
noncomputable section

abbrev LogSpace (r c : ℕ) := (Fin r → ℝ) × (Fin c → ℝ)

def logWeight {r c : ℕ} (u : LogSpace r c) : ℝ :=
  (∏ i, gammaKernel (1 / 2) (u.1 i)) * ∏ j, gammaKernel 1 (u.2 j)

def logParameter {r c : ℕ} (δ : ℝ) (N : ℕ) (u : LogSpace r c) : ℝ :=
  archExponent r c δ + -Real.log (N : ℝ) + ((∑ i, u.1 i) + ∑ j, u.2 j)

def logCell (r c : ℕ) (δ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if N = 0 then 0 else
    ∫ u : LogSpace r c, logWeight u * Real.exp (x * logParameter δ N u)

theorem log_cell_at (r c : ℕ) (δ : ℝ) {N : ℕ} (hN : N ≠ 0)
    {x : ℝ} (hx : 2 ≤ x) :
    (logCell r c δ N x : ℂ) =
      Complex.exp ((x : ℂ) * (archExponent r c δ : ℂ)) *
      Complex.Gamma ((x : ℂ) / 2) ^ r * Complex.Gamma (x : ℂ) ^ c *
        (Real.exp (x * -Real.log (N : ℝ)) : ℂ) := by
  let f (t : ℝ) := gammaKernel (1 / 2) t * Real.exp (x * t)
  let g (t : ℝ) := gammaKernel 1 t * Real.exp (x * t)
  let a := Real.exp (x * archExponent r c δ) * Real.exp (x * -Real.log (N : ℝ))
  have he (u : LogSpace r c) : logWeight u * Real.exp (x * logParameter δ N u) =
      a * ((∏ i, f (u.1 i)) * ∏ j, g (u.2 j)) := by
    unfold logWeight logParameter a f g
    simp only [mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
    ring
  have hf : ((∫ t, f t : ℝ) : ℂ) = Complex.Gamma ((x : ℂ) / 2) := by
    have hh := (kernel_moment (by norm_num : (0 : ℝ) < 1 / 2) hx).2
    rw [show ((((1 / 2 : ℝ) * x : ℝ) : ℂ)) = (x : ℂ) / 2 by push_cast; ring] at hh
    exact hh
  have hg : ((∫ t, g t : ℝ) : ℂ) = Complex.Gamma (x : ℂ) := by
    simpa only [one_mul, g] using (kernel_moment one_pos hx).2
  rw [logCell, if_neg hN]
  simp_rw [he]
  have hp : (∫ u : LogSpace r c, (∏ i, f (u.1 i)) * ∏ j, g (u.2 j)) =
      (∫ y : Fin r → ℝ, ∏ i, f (y i)) * (∫ z : Fin c → ℝ, ∏ j, g (z j)) :=
    integral_prod_mul (μ := volume) (ν := volume)
      (fun y : Fin r → ℝ => ∏ i, f (y i)) (fun z : Fin c → ℝ => ∏ j, g (z j))
  rw [integral_const_mul, hp,
    integral_fintype_prod_volume_eq_pow f, integral_fintype_prod_volume_eq_pow g,
    Fintype.card_fin, Fintype.card_fin]
  unfold a
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow, hf, hg, Complex.ofReal_exp, Complex.ofReal_mul]
  ring

theorem log_cell_sum (K : Type) [Field K] [NumberField K] (r c : ℕ) (δ : ℝ)
    {x : ℝ} (hx : 2 ≤ x) :
    HasSum (fun I : Ideal (𝓞 K) => (logCell r c δ (Ideal.absNorm I) x : ℂ))
      (dedekindMoment K r c δ x) := by
  have hx1 : 1 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let C := Complex.exp ((x : ℂ) * (archExponent r c δ : ℂ)) *
    Complex.Gamma ((x : ℂ) / 2) ^ r * Complex.Gamma (x : ℂ) ^ c
  refine ((EP.hasSum_weight K (z := x) hx1).mul_left C).congr_fun ?_
  intro I
  change (logCell r c δ (Ideal.absNorm I) x : ℂ) = C * EP.weight K x I
  by_cases hn : Ideal.absNorm I = 0
  · simp [EP.weight, hn, logCell]
  rw [log_cell_at r c δ hn hx]
  change C * _ = C * EP.weight K x I
  congr 1
  have hp : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [EP.weight, LSeries.term_of_ne_zero hn, one_div, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp, mul_neg,
    mul_comm x, Real.exp_neg, Complex.ofReal_inv]

end
end FrontierPrime.Expanded
