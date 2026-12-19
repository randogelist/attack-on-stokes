import PreLean.Spine.Admission.PAHVRBRPreservation

/-!
# A moving value coordinate in the finite binomial sum

After rescaling by 4^k the integer 2 contributes the same term for every
value index k. For k ≥ N the other prime powers have a common geometric
bound, even as the cutoff N increases.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

private def rowAtom (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * (GP.weight n : ℂ)

private theorem value_atom (k n : ℕ) :
    mangoldtBeta {(k, 0)} (MvPolynomial.X (k, 0)) n =
      rowAtom n * (point n : ℂ) ^ k := by
  have hf : GP.feature k 0 n = point n ^ k := by
    rw [GP.feature, pow_zero, point, div_pow, one_pow, ← pow_mul]
  simp only [mangoldtBeta, beta, Finset.sum_singleton, gradient,
    MvPolynomial.pderiv_X_self, map_one, one_mul, hf, Complex.ofReal_mul,
    Complex.ofReal_pow, rowAtom, mul_assoc]

private theorem rowAtom_summable : Summable (fun n => ‖rowAtom n‖) := by
  apply summable_norm_iff.mpr
  simpa only [value_atom, pow_zero, mul_one] using
    (ahvr_even_hasSum {(0, 0)} (MvPolynomial.X (0, 0)) 0).summable

private def scaledTerm (k N n : ℕ) : ℂ :=
  rowAtom n * ((4 * point n : ℝ) : ℂ) ^ k * ((1 + point n : ℝ) : ℂ) ^ N

private theorem scaled_row (k N : ℕ) :
    (4 : ℂ) ^ k * ahvrFiniteBinomial ahvrExplicitInput
      (MvPolynomial.X (k, 0) : Poly).vars (MvPolynomial.X (k, 0)) N =
      ∑ n ∈ Finset.range N, scaledTerm k N n := by
  simp only [MvPolynomial.vars_X, ahvrFiniteBinomial, Finset.sum_singleton,
    MvPolynomial.pderiv_X_self, map_one, one_mul, ahvrBinomialCutoff, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [value_atom, scaledTerm, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow]
  rw [← mul_assoc, mul_left_comm ((4 : ℂ) ^ k) (rowAtom n)]

private theorem scaledTerm_one (k N : ℕ) :
    scaledTerm k N 1 = ((Real.log 2 : ℝ) : ℂ) / 8 * (5 / 4 : ℂ) ^ N := by
  have hΛ : ArithmeticFunction.vonMangoldt (1 + 1) = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hw : (GP.weight 1 : ℂ) = 1 / 8 := by norm_num [GP.weight]
  have h4 : ((4 * point 1 : ℝ) : ℂ) = 1 := by norm_num [point]
  have h5 : ((1 + point 1 : ℝ) : ℂ) = 5 / 4 := by norm_num [point]
  rw [scaledTerm, rowAtom, hΛ, hw, h4, h5, one_pow, mul_one, ← div_eq_mul_one_div]

private theorem scaledTerm_bound {k N n : ℕ} (hk : N ≤ k) (hn : n ≠ 1) :
    ‖scaledTerm k N n‖ ≤ ‖rowAtom n‖ * (8 / 9 : ℝ) ^ N := by
  by_cases h0 : n = 0
  · subst n
    simp [scaledTerm, rowAtom, ArithmeticFunction.vonMangoldt_apply_one]
  have hp := (point_mem n).1
  have hu : point n ≤ 1 / 9 :=
    (point_strictAnti.antitone (by omega : 2 ≤ n)).trans_eq (by norm_num [point])
  have hb : 4 * point n * (1 + point n) ≤ 8 / 9 := by
    calc
      _ ≤ (4 / 9 : ℝ) * 2 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
      _ = _ := by norm_num
  rw [scaledTerm, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 4 * point n),
    Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + point n), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity : 0 ≤ 4 * point n) (by linarith) hk)
    (by positivity : 0 ≤ (1 + point n) ^ N)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb N

/-- The remainder after the term at 2 tends to zero in absolute value. -/
theorem brDiagonalRow_limit (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N : ℕ => (4 : ℂ) ^ (k N) * ahvrFiniteBinomial ahvrExplicitInput
        (MvPolynomial.X (k N, 0) : Poly).vars (MvPolynomial.X (k N, 0)) N -
      ((Real.log 2 : ℝ) : ℂ) / 8 * (5 / 4 : ℂ) ^ N) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (8 / 9 : ℝ)) (by norm_num)).const_mul (∑' n, ‖rowAtom n‖)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hk, eventually_gt_atTop (1 : ℕ)] with N hN h1
  rw [scaled_row, ← scaledTerm_one (k N) N,
    ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr h1), add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ (Finset.range N).erase 1, ‖rowAtom n‖ * (8 / 9 : ℝ) ^ N :=
      Finset.sum_le_sum fun n hn => scaledTerm_bound hN (Finset.mem_erase.mp hn).1
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (rowAtom_summable.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (by positivity)

end Secondgen.Admission
