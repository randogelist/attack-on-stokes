import FRONTIER_PRIME.UniformChebotarev.KernelTail
import FRONTIER_PRIME.UniformChebotarev.Poisson

/-! A common positive majorant for the averaged kernel at every ordinate. -/

set_option autoImplicit false

namespace FrontierPrime.UC

theorem kernel_weight {v : ℕ} (hv : 2 ≤ v) {z : ℂ} (hz : z.re = (1 : ℝ) / 2) :
    ‖kernel v z‖ ≤ 80 * Real.sqrt (v : ℝ) *
      (∑ j ∈ Finset.Icc 1 v, poisson j z / (j : ℝ)) := by
  have hscale : 0 ≤ 80 * Real.sqrt (v : ℝ) := by positivity
  rcases le_or_gt (v : ℝ) |z.im| with him | him
  · have hv1 : 1 ≤ v := by omega
    calc
      ‖kernel v z‖ ≤ 16 * Real.sqrt (v : ℝ) * (v : ℝ) / z.im ^ 2 :=
        kernel_tail hv hz him
      _ = 80 * Real.sqrt (v : ℝ) * ((v : ℝ) / (5 * z.im ^ 2)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (poisson_tail hz hv1 him) hscale
  · let k : ℕ := ⌊|z.im|⌋₊ + 1
    have hk : 1 ≤ k := Nat.succ_pos _
    have hkv : k ≤ v := by
      change ⌊|z.im|⌋₊ < v
      exact (Nat.floor_lt (abs_nonneg z.im)).mpr him
    have hlo : (k : ℝ) - 1 ≤ |z.im| := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact Nat.floor_le (abs_nonneg _)
    have hhi : |z.im| ≤ (k : ℝ) := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    calc
      ‖kernel v z‖ ≤ 8 * Real.sqrt (v : ℝ) / (k : ℝ) :=
        kernel_line hv hk hz hlo
      _ ≤ 16 * Real.sqrt (v : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _)
      _ = 80 * Real.sqrt (v : ℝ) * (1 / (5 * (k : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (poisson_lower hz hk hkv hhi) hscale

end FrontierPrime.UC
