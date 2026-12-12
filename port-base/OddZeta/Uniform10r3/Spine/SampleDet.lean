import OddZeta.Uniform10r3.Spine.SampleIdentity
import OddZeta.Uniform10r3.Spine.ReversePowers

/-! Scale a sampled determinant into the reciprocal alternant. The powers
of its nodes cancel before taking norms, including for repeated nodes. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem sample_det {r t : ℕ} (I : Pick r t) (z : Fin (size r t) → ℂ)
    (E : Fin (size r t) → ℝ) (hz : ∀ i, z i ≠ 0) :
    (M t : ℝ) ^ (2 * ∑ i, reversed I i) *
        ‖(Matrix.of fun i j => rowAt I (z j) (E j) i).det‖ =
      Real.exp ((∑ j, E j) / 2) *
        ‖(Alternant.powers (reversed I) (fun j => ((M t : ℂ) / z j) ^ 2)).det‖ := by
  let c : Fin (size r t) → ℂ :=
    fun j => (Real.exp (E j / 2) : ℂ) / z j ^ (2 * halfDegree r t)
  have hc : (∏ j, c j) * (∏ j, z j ^ (2 * halfDegree r t)) =
      ∏ j, (Real.exp (E j / 2) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact div_mul_cancel₀ _ (pow_ne_zero _ (hz j))
  have hd : (Matrix.of fun i j => rowAt I (z j) (E j) i).det =
      (∏ j, c j) * (Alternant.powers (fun i => 2 * (I i).val) z).det := by
    rw [← Matrix.det_mul_row]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, rowAt, Alternant.powers, c, pow_mul]
  have hid : (M t : ℂ) ^ (2 * ∑ i, reversed I i) *
        (Matrix.of fun i j => rowAt I (z j) (E j) i).det =
      (∏ j, (Real.exp (E j / 2) : ℂ)) *
        (Alternant.powers (reversed I) (fun j => ((M t : ℂ) / z j) ^ 2)).det := by
    rw [hd, mul_left_comm _ (∏ j, c j), reversed_det I (M t : ℂ) z hz,
      ← mul_assoc, hc]
  have he : ‖∏ j, (Real.exp (E j / 2) : ℂ)‖ = Real.exp ((∑ j, E j) / 2) := by
    rw [norm_prod, Finset.sum_div, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ => Complex.norm_of_nonneg (Real.exp_pos _).le
  simpa only [norm_mul, norm_pow, Complex.norm_natCast, he] using
    congrArg (fun w : ℂ => ‖w‖) hid

end UniformOddZeta.Sampling
