import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile

/-! Uniform bounds for consecutive differences of the reciprocal moments. -/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem variation_tangent (r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((r : ℝ) + 1) * (x ^ r * (1 - x)) ≤ 1 - x ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := mul_le_mul_of_nonneg_left ih hx
    have hmono := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := r + 1) hx hx1) (sub_nonneg.mpr hx1)
    simp only [Nat.cast_succ, pow_succ] at hrec hmono ⊢
    linear_combination hrec + hmono

private theorem variation_weight {k r : ℕ} (hr : r + r ≤ k)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ k * (1 - x) ≤ x ^ r / ((r : ℝ) + 1) := by
  have ht := (variation_tangent r hx hx1).trans (sub_le_self _ (pow_nonneg hx _))
  calc
    x ^ k * (1 - x) ≤ x ^ (r + r) * (1 - x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx1 hr) (sub_nonneg.mpr hx1)
    _ ≤ x ^ r / ((r : ℝ) + 1) := by
      rw [pow_add, le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left ht (pow_nonneg hx r)
      linear_combination h

private theorem variation_major {k r : ℕ} (hr : k + 1 ≤ 2 * (r + 1)) :
    major r / ((r : ℝ) + 1) ≤ 8 / ((k : ℝ) + 1) ^ 2 := by
  have h : (k : ℝ) + 1 ≤ 2 * ((r : ℝ) + 1) := by exact_mod_cast hr
  have hs := pow_le_pow_left₀ (by positivity) h 2
  refine (div_le_div_of_nonneg_right (major_bound r)
    (by positivity : 0 ≤ (r : ℝ) + 1)).trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 2 * hs

/-- Differencing the moments contributes a factor 1 − x at each node.
Half of the original power of x suffices to control this factor. -/
theorem moment_step {g f : ℕ → ℂ}
    (h : ∀ j : ℕ, LSeriesHasSum g (3 + 2 * (j : ℂ)) (f j))
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) (k : ℕ) :
    ‖delta f (k + 1) - delta f k‖ ≤ 8 / ((k : ℝ) + 1) ^ 2 := by
  let r := k / 2
  have hr : r + r ≤ k := by unfold r; omega
  have hr' : k + 1 ≤ 2 * (r + 1) := by unfold r; omega
  refine le_trans ?_ (variation_major hr')
  have hd := (delta_moment h (k + 1)).sub (delta_moment h k)
  refine hd.norm_le_of_bounded ((major_sum r).div_const ((r : ℝ) + 1)) ?_
  intro n
  obtain ⟨hx, hx1⟩ := major_node_mem n
  have hp := mul_nonneg (pow_nonneg hx k) (sub_nonneg.mpr hx1)
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have he : atom g n * (node n : ℂ) ^ k - atom g n * (node n : ℂ) ^ (k + 1) =
      atom g n * ((node n ^ k * (1 - node n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, pow_succ]
    ring
  change ‖atom g n * (node n : ℂ) ^ (k + 1) - atom g n * (node n : ℂ) ^ k‖ ≤
    (1 / ((n : ℝ) + 1) ^ 3 * node n ^ r) / ((r : ℝ) + 1)
  rw [norm_sub_rev, he, norm_mul, Complex.norm_of_nonneg hp, atom, norm_div,
    norm_pow, hn, mul_div_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right (hg _) (by positivity))
    (variation_weight hr hx hx1) hp (by positivity)

private theorem variation_right (j : ℕ) : 1 < (3 + 2 * (j : ℂ)).re := by
  simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- The same estimate controls variation of the positive majorant. -/
theorem major_step (k : ℕ) : |major (k + 1) - major k| ≤ 8 / ((k : ℝ) + 1) ^ 2 := by
  let f : ℕ → ℂ := fun j => riemannZeta (3 + 2 * (j : ℂ))
  refine (abs_norm_sub_norm_le (delta f (k + 1)) (delta f k)).trans
    (moment_step (g := 1) (f := f) ?_ ?_ k)
  · intro j
    exact LSeriesHasSum_one (variation_right j)
  · intro n
    simp

open scoped LSeries.notation ArithmeticFunction.Moebius

/-- The bound is uniform in the character and the modulus. -/
theorem dirichlet_step {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ‖delta (samples χ.LFunction) (k + 1) - delta (samples χ.LFunction) k‖ ≤
      8 / ((k : ℝ) + 1) ^ 2 := by
  refine moment_step (g := ↗χ * ↗μ) ?_ ?_ k
  · intro j
    have hs := variation_right j
    refine LSeriesHasSum_iff.mpr ⟨χ.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs), ?_⟩
    rw [samples, χ.LFunction_eq_LSeries hs]
    exact (inv_eq_of_mul_eq_one_right
      (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)).symm
  · intro n
    have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg (μ n : ℂ)) (χ.norm_le_one n)).trans hμ

#print axioms moment_step
#print axioms major_step
#print axioms dirichlet_step

end Secondgen.Admission.OddURH

end
