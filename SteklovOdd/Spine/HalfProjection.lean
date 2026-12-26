import Spine.HalfDensity

/-! Least squares for the finite cosine series on the half-period. -/

namespace SteklovOdd

noncomputable def halfCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (2 / Real.pi) * cosMoment f i

noncomputable def halfAverage (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, f x) / Real.pi

private theorem half_sq_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - g x) ^ 2) =
      (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) + (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) -
        2 * (∫ x in (0 : ℝ)..Real.pi, f x * g x) := by
  have he (x : ℝ) : (f x - g x) ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by ring
  have hp : Continuous (fun x => 2 * (f x * g x)) := continuous_const.mul (hf.mul hg)
  simp only [he]
  rw [intervalIntegral.integral_sub (f := fun x => f x ^ 2 + g x ^ 2) (((hf.pow 2).add (hg.pow 2)).intervalIntegrable _ _)
      (hp.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x => f x ^ 2) (g := fun x => g x ^ 2) ((hf.pow 2).intervalIntegrable _ _)
      ((hg.pow 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]

private theorem half_error_formula {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℝ) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - (c + halfSeries v N x)) ^ 2) =
      (∫ x in (0 : ℝ)..Real.pi, f x ^ 2) +
        (Real.pi * c ^ 2 - 2 * (c * ∫ x in (0 : ℝ)..Real.pi, f x)) +
        ∑ i ∈ Finset.range N, (Real.pi / 2 * (v i) ^ 2 - 2 * (v i * cosMoment f i)) := by
  have hv := continuous_halfSeries v N
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  have hpair : (∫ x in (0 : ℝ)..Real.pi, (f x - c) * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment f i := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x => f x * halfSeries v N x) (g := fun x => c * halfSeries v N x) ((hf.mul hv).intervalIntegrable _ _)
        ((hc.mul hv).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, halfSeries_mean, mul_zero, sub_zero,
      integral_mul_halfSeries hf]
  have he (x : ℝ) : f x - (c + halfSeries v N x) = f x - c - halfSeries v N x := by ring
  simp only [he]
  rw [half_sq_sub (f := fun x => f x - c) (hf.sub hc) hv, half_sq_sub hf hc, hpair, halfSeries_sq,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem halfAverage_mul (f : ℝ → ℝ) :
    Real.pi * halfAverage f = ∫ x in (0 : ℝ)..Real.pi, f x := by
  rw [halfAverage, mul_comm, div_mul_cancel₀ _ Real.pi_pos.ne']

theorem halfCoeff_mul (f : ℝ → ℝ) (i : ℕ) :
    Real.pi / 2 * halfCoeff f i = cosMoment f i := by
  rw [halfCoeff, ← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ two_ne_zero,
    div_self Real.pi_pos.ne', one_mul]

private theorem half_quadratic_min {p a b : ℝ} (hp : 0 ≤ p) (h : p * a = b) (x : ℝ) :
    p * a ^ 2 - 2 * (a * b) ≤ p * x ^ 2 - 2 * (x * b) := by
  rw [← h, ← sub_nonneg, show p * x ^ 2 - 2 * (x * (p * a)) -
    (p * a ^ 2 - 2 * (a * (p * a))) = p * (x - a) ^ 2 by ring]
  exact mul_nonneg hp (sq_nonneg _)

theorem halfProjection_le {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (f x - (halfAverage f + halfSeries (halfCoeff f) N x)) ^ 2) ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x - (c + halfSeries v N x)) ^ 2 := by
  rw [half_error_formula hf, half_error_formula hf]
  refine add_le_add (add_le_add le_rfl (half_quadratic_min Real.pi_pos.le
    (halfAverage_mul f) c)) (Finset.sum_le_sum ?_)
  intro i _
  exact half_quadratic_min Real.pi_div_two_pos.le (halfCoeff_mul f i) (v i)

theorem halfProjection_close {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, (∫ x in (0 : ℝ)..Real.pi,
      (f x - (halfAverage f + halfSeries (halfCoeff f) N x)) ^ 2) ≤ δ := by
  have hp := div_pos hδ Real.pi_pos
  obtain ⟨c, v, N, he⟩ := halfSeries_dense hf (Real.sqrt_pos.mpr hp)
  refine ⟨N, (halfProjection_le hf c v N).trans ?_⟩
  have hc : Continuous (fun x => (f x - (c + halfSeries v N x)) ^ 2) :=
    (hf.sub (continuous_const.add (continuous_halfSeries v N))).pow 2
  calc
    _ ≤ (∫ _x in (0 : ℝ)..Real.pi, δ / Real.pi) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro x hx
      have h := pow_le_pow_left₀ (abs_nonneg _) (he x hx).le 2
      rwa [sq_abs, Real.sq_sqrt hp.le] at h
    _ = δ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
        div_mul_cancel₀ _ Real.pi_pos.ne']

end SteklovOdd
