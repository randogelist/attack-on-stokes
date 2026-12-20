import FRONTIER_PRIME.DegreeFactorization.RootFields

/-! A determinant estimate from the arithmetic and geometric means
of the eigenvalues of the Gram matrix. It also covers singular matrices. -/

namespace FrontierPrime.DB
open scoped Matrix ComplexOrder
set_option autoImplicit false

variable {ι : Type} [Fintype ι]

private theorem prod_le_of_sum (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    {C : ℝ} (hs : ∑ i, v i ≤ C * (Fintype.card ι : ℝ)) :
    ∏ i, v i ≤ C ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI := h
    simp
  | inr h =>
    letI := h
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hp : 0 ≤ ∏ i, v i := Finset.prod_nonneg (fun i _ => hv i)
    have hmean : (∏ i, v i) ^ ((Fintype.card ι : ℝ)⁻¹) ≤
        (∑ i, v i) / (Fintype.card ι : ℝ) := by
      simpa using Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ)) v
        (fun _ _ => zero_le_one) (by simpa using hc) (fun i _ => hv i)
    have hle := hmean.trans ((div_le_iff₀ hc).mpr hs)
    have hu := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hle (Fintype.card ι)
    have hne : Fintype.card ι ≠ 0 := Fintype.card_pos.ne'
    rw [Real.rpow_inv_natCast_pow hp hne] at hu
    exact hu

private theorem gram_trace_le (M : Matrix ι ι ℂ) (h : ∀ i j, ‖M i j‖ ≤ 2) :
    ‖(Mᴴ * M).trace‖ ≤ 4 * (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := by
  have hd (i : ι) : ‖(Mᴴ * M) i i‖ ≤ 4 * (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : ι, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
        exact (mul_le_mul (h j i) (h j i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      _ = _ := by simp [mul_comm]
  change ‖∑ i, (Mᴴ * M) i i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (4 : ℝ) * (Fintype.card ι : ℝ) :=
      Finset.sum_le_sum (fun i _ => hd i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem gram_det_le {𝕜 : Type} [RCLike 𝕜] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) (hg : G.PosSemidef) {C : ℝ}
    (ht : ‖G.trace‖ ≤ C * (Fintype.card ι : ℝ)) :
    ‖G.det‖ ≤ C ^ Fintype.card ι := by
  have hn : ∀ i, 0 ≤ hg.isHermitian.eigenvalues i := hg.eigenvalues_nonneg
  have hp : 0 ≤ ∏ i, hg.isHermitian.eigenvalues i := Finset.prod_nonneg (fun i _ => hn i)
  have hs : 0 ≤ ∑ i, hg.isHermitian.eigenvalues i := Finset.sum_nonneg (fun i _ => hn i)
  rw [hg.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum,
    RCLike.norm_ofReal, abs_of_nonneg hs] at ht
  rw [hg.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod,
    RCLike.norm_ofReal, abs_of_nonneg hp]
  exact prod_le_of_sum _ hn ht

theorem det_bound [DecidableEq ι] (M : Matrix ι ι ℂ) (h : ∀ i j, ‖M i j‖ ≤ 2) :
    ‖M.det‖ ^ 2 ≤ ((4 : ℝ) * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  have he := gram_det_le (Mᴴ * M) (Matrix.posSemidef_conjTranspose_mul_self M)
    (gram_trace_le M h)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, ← pow_two] at he
  exact he

end FrontierPrime.DB
