import OddZeta.Uniform10r3.Spine.Samples

/-! A summable majorant independent of the scale and the truncation length. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Filter

def realEnvelope (r t : ℕ) (D : ℝ) (m : ℕ) : ℝ :=
  Real.exp D / (endpoint t m) ^ (2 * width r + 1)

theorem realEnvelope_nonneg (r t : ℕ) (D : ℝ) (m : ℕ) : 0 ≤ realEnvelope r t D m := by
  unfold realEnvelope endpoint
  positivity

theorem weight_budget (r : ℕ) (h3 : 3 ≤ r) (D : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ,
      (∑ m ∈ Finset.range N, realEnvelope r t D m) ≤ Real.exp (1 * Real.log (M t)) := by
  let f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2
  have hs : Summable f := by
    have hh := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    simpa only [f, Nat.cast_add, Nat.cast_one] using hh
  have hp : 2 ≤ 2 * width r + 1 := by unfold width; omega
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp D * ∑' m, f m)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with t ht ht1
  intro N
  have hm : 0 < (M t : ℝ) := by exact_mod_cast (show 0 < M t by unfold M; omega)
  rw [one_mul, Real.exp_log hm]
  calc
    _ ≤ ∑ m ∈ Finset.range N, Real.exp D * f m := by
      refine Finset.sum_le_sum fun m _ => ?_
      have he : (m : ℝ) + 1 ≤ endpoint t m := by
        unfold endpoint
        exact_mod_cast (show m + 1 ≤ M t + 1 + m by omega)
      have he1 : 1 ≤ endpoint t m :=
        (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans he
      have hpow : ((m : ℝ) + 1) ^ 2 ≤ (endpoint t m) ^ (2 * width r + 1) :=
        (pow_le_pow_left₀ (by positivity) he 2).trans (pow_le_pow_right₀ he1 hp)
      unfold realEnvelope f
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left (Real.exp_pos D).le (by positivity) hpow
    _ ≤ Real.exp D * ∑' m, f m := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum (Finset.range N) (fun m _ => by unfold f; positivity))
        (Real.exp_pos D).le
    _ ≤ (K : ℝ) := hK.le
    _ ≤ (M t : ℝ) := by exact_mod_cast (show K ≤ M t by unfold M; omega)

end UniformOddZeta.Sampling
