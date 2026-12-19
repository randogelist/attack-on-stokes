import PreLean.Spine.Admission.PAHVRBinomial
import PreLean.Spine.Admission.PAHVRBinomialBounds
import PreLean.Spine.Admission.PAHVRApprox

/-!
# Finite binomial responses at approximate jets

At stage N include just the integers 1 through N. The atom at 1 has
von Mangoldt weight zero. Each row, even before truncation, is o(2^N).
This leaves room to approximate the evaluated partial derivatives.
-/

noncomputable section

namespace Secondgen.Admission
open Filter
open scoped Topology

/-- Arithmetic truncation with the exact gradient. -/
def ahvrBinomialCutoff (I : Finset Index) (p : Poly) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, mangoldtBeta I p n * ((1 + point n : ℝ) : ℂ) ^ N

/-- Evaluate the partials at the supplied finite input. The rows are independent
of the polynomial and use the exact finite prime-power weights. -/
def ahvrFiniteBinomial (X : ℕ → Index → ℂ) (I : Finset Index) (p : Poly) (N : ℕ) : ℂ :=
  ∑ i ∈ I, MvPolynomial.aeval (X N) (MvPolynomial.pderiv i p) *
    ahvrBinomialCutoff {i} (MvPolynomial.X i) N

theorem ahvrBinomialCutoff_eq (I : Finset Index) (p : Poly) (N : ℕ) :
    ahvrBinomialCutoff I p N =
      ∑ i ∈ I, gradient p i * ahvrBinomialCutoff {i} (MvPolynomial.X i) N := by
  simp only [ahvrBinomialCutoff, mangoldtBeta, beta, Finset.sum_singleton,
    gradient, MvPolynomial.pderiv_X_self, map_one, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  ac_rfl

private theorem abs_summable_atoms (I : Finset Index) (p : Poly) :
    Summable (fun n => ‖mangoldtBeta I p n‖) := by
  apply summable_norm_iff.mpr
  simpa only [pow_zero, mul_one] using (ahvr_even_hasSum I p 0).summable

/-- The arithmetic cutoff grows with the exponent, so fixed-shift convergence
alone would not suffice here. -/
theorem ahvrBinomialCutoff_error (I : Finset Index) (p : Poly) :
    Tendsto (fun N => ahvrBinomial I p N - ahvrBinomialCutoff I p N) atTop (𝓝 0) := by
  refine (ahvrBinomial_tail _ (abs_summable_atoms I p)).congr' ?_
  filter_upwards with N
  let f (n : ℕ) := mangoldtBeta I p n * ((1 + point n : ℝ) : ℂ) ^ N
  let g (n : ℕ) := if n < N then f n else 0
  have hg : HasSum g (∑ n ∈ Finset.range N, g n) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    exact if_neg (fun h => hn (Finset.mem_range.mpr h))
  have he : (∑ n ∈ Finset.range N, g n) = ahvrBinomialCutoff I p N :=
    Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
  rw [he] at hg
  apply HasSum.tsum_eq
  refine ((ahvrBinomial_hasSum I p N).sub hg).congr_fun ?_
  intro n
  by_cases hn : n < N <;> simp only [g, f, hn, if_true, if_false, sub_self, sub_zero]

theorem ahvrBinomial_div_two_pow (I : Finset Index) (p : Poly) :
    Tendsto (fun N : ℕ => ahvrBinomial I p N / (2 : ℂ) ^ N) atTop (𝓝 0) := by
  have h0 : mangoldtBeta I p 0 = 0 := by
    simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one]
  refine (ahvrBinomial_scaled _ (abs_summable_atoms I p) h0).congr' ?_
  filter_upwards with N
  rw [(ahvrBinomial_hasSum I p N).tsum_eq]

private theorem div_two_pow_error {u : ℕ → ℂ} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => u N / (2 : ℂ) ^ N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_div, norm_pow, Complex.norm_two] using
    h.norm.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

theorem ahvrBinomialCutoff_div_two_pow (I : Finset Index) (p : Poly) :
    Tendsto (fun N : ℕ => ahvrBinomialCutoff I p N / (2 : ℂ) ^ N) atTop (𝓝 0) := by
  have h := (ahvrBinomial_div_two_pow I p).sub (div_two_pow_error (ahvrBinomialCutoff_error I p))
  simpa only [sub_div, sub_sub_cancel, sub_zero] using h

variable {X : ℕ → Index → ℂ}

/-- For each fixed polynomial the errors from the moving arithmetic cutoff
and the approximate gradient tend to zero in absolute value. -/
theorem ahvrFiniteBinomial_error
    (hX : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖X N i - zetaJet i‖) atTop (𝓝 0))
    (I : Finset Index) (p : Poly) :
    Tendsto (fun N => ahvrFiniteBinomial X I p N - ahvrBinomial I p N) atTop (𝓝 0) := by
  have h : Tendsto (fun N => ahvrFiniteBinomial X I p N - ahvrBinomialCutoff I p N)
      atTop (𝓝 (∑ _i ∈ I, (0 : ℂ))) := by
    simp only [ahvrFiniteBinomial, ahvrBinomialCutoff_eq I p, ← Finset.sum_sub_distrib]
    refine tendsto_finsetSum I ?_
    intro i _
    have hd : Tendsto (fun N : ℕ => (2 : ℂ) ^ N *
        (MvPolynomial.aeval (X N) (MvPolynomial.pderiv i p) - gradient p i))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [gradient, norm_mul, norm_pow, Complex.norm_two] using
        ahvr_approx_eval hX (MvPolynomial.pderiv i p)
    have ht := hd.mul (ahvrBinomialCutoff_div_two_pow {i} (MvPolynomial.X i))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards with N
    rw [← sub_mul]
    field_simp
  rw [Finset.sum_const_zero] at h
  have ht := h.sub (ahvrBinomialCutoff_error I p)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

theorem ahvrFiniteBinomial_div_two_pow
    (hX : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖X N i - zetaJet i‖) atTop (𝓝 0))
    (I : Finset Index) (p : Poly) :
    Tendsto (fun N : ℕ => ahvrFiniteBinomial X I p N / (2 : ℂ) ^ N) atTop (𝓝 0) := by
  have h := (div_two_pow_error (ahvrFiniteBinomial_error hX I p)).add
    (ahvrBinomial_div_two_pow I p)
  simpa only [sub_div, sub_add_cancel, zero_add] using h

end Secondgen.Admission
