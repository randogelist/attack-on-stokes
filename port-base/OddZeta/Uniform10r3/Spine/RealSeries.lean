import Mathlib
import OddZeta.Uniform10r3.Spine.PowerSums
import OddZeta.Uniform10r3.Spine.ChordSeries

/-! Logarithmic expansion of the normalized centered product. -/
noncomputable section
namespace UniformOddZeta.Sampling

def profile (a : ℕ) (m : ℝ) : ℝ :=
  ∏ j ∈ Finset.range a, (1 - ((↑(j + 1 : ℕ) : ℝ) / m) ^ 2)

private theorem profile_radius {a j : ℕ} {m : ℝ} (hm : (a : ℝ) < m)
    (hj : j ∈ Finset.range a) : ((↑(j + 1 : ℕ) : ℝ) / m) ^ 2 < 1 := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.cast_nonneg a) hm
  have hj' : j + 1 ≤ a := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hu : (↑(j + 1 : ℕ) : ℝ) / m < 1 :=
    (div_lt_one hm0).mpr (lt_of_le_of_lt (by exact_mod_cast hj') hm)
  have hl : 0 ≤ (↑(j + 1 : ℕ) : ℝ) / m := by positivity
  linarith only [mul_pos (sub_pos.mpr hu) (add_pos_of_pos_of_nonneg zero_lt_one hl)]

theorem profile_pos (a : ℕ) (m : ℝ) (hm : (a : ℝ) < m) : 0 < profile a m :=
  Finset.prod_pos fun _ hj => sub_pos.mpr (profile_radius hm hj)

theorem profile_term_zero (a : ℕ) (m : ℝ) :
    totalPow a (2 * 0) / ((↑(0 : ℕ) : ℝ) * m ^ (2 * (0 : ℕ))) = 0 := by
  simp

/-- The term at n = 0 vanishes by division by zero, just as in radialWeight. -/
theorem profile_series (a : ℕ) (m : ℝ) (hm : (a : ℝ) < m) :
    HasSum (fun n : ℕ => totalPow a (2 * n) / ((n : ℝ) * m ^ (2 * n)))
      (-Real.log (profile a m)) := by
  have hn : ∀ j ∈ Finset.range a, 1 - ((↑(j + 1 : ℕ) : ℝ) / m) ^ 2 ≠ 0 :=
    fun _ hj => (sub_pos.mpr (profile_radius hm hj)).ne'
  have he (x : ℝ) :
      (fun n : ℕ => x ^ (2 * n) / ((n : ℝ) * m ^ (2 * n))) =
        Fourier.radialWeight ((x / m) ^ 2) := by
    funext n
    rw [Fourier.radialWeight, ← pow_mul, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  unfold profile totalPow
  rw [Real.log_prod hn, ← Finset.sum_neg_distrib]
  simp only [Finset.sum_div]
  refine hasSum_sum fun j hj => ?_
  rw [he]
  exact Fourier.weight_series _ (sq_nonneg _) (profile_radius hm hj)

end UniformOddZeta.Sampling
