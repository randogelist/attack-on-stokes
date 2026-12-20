import FRONTIER_WITNESS.Spine.PrimesData
import FRONTIER_WITNESS.Spine.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The integer comparison uses only sixteenth powers.
The relative error 1/2048 costs at most 1/16384 in the base-two log coordinate. -/

namespace FrontierWitness

private theorem cell_of_sixteenth_power {r j : ℕ} (hr : 0 < r)
    (lo : 2^(800+j) < r^16) (hi : 2048 * r^16 ≤ 2049 * 2^(800+j)) :
    (j : ℝ) / 16 < coord (2^50) r ∧ coord (2^50) r ≤ (j : ℝ) / 16 + 1/16384 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hL : (2 : ℝ)^(800+j) < (r : ℝ)^16 := by exact_mod_cast lo
  have hU : (r : ℝ)^16 ≤ (2049/2048) * (2 : ℝ)^(800+j) := by
    rw [div_mul_eq_mul_div₀, le_div_iff₀ (by norm_num : (0 : ℝ) < 2048),
      mul_comm _ (2048 : ℝ)]
    exact_mod_cast hi
  have h₁ := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) (800 + j)) hL
  have h₂ := Real.log_le_log (pow_pos hr' 16) hU
  rw [Real.log_mul (by norm_num : (2049 : ℝ)/2048 ≠ 0)
    (by positivity : (2 : ℝ)^(800+j) ≠ 0)] at h₂
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h₁ h₂
  have he : Real.log (2049/2048) ≤ 1/2048 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2049/2048)).trans (by norm_num)
  have hl : (1 : ℝ)/2 ≤ Real.log 2 :=
    le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold coord
  rw [Real.log_div hr'.ne' (by norm_num : (2 : ℝ)^50 ≠ 0), Real.log_pow, Nat.cast_ofNat]
  constructor
  · apply (lt_div_iff₀ hp).2
    linear_combination h₁ / 16
  · apply (div_le_iff₀ hp).2
    linear_combination h₂ / 16 + he / 16 + hl / 16384

/-- Exact grid placement, independent of the primality certificates. -/
theorem nodes_cells (j : Fin 16) :
    (j.val : ℝ) / 16 < coord (2^50) (nodes j) ∧
      coord (2^50) (nodes j) ≤ (j.val : ℝ)/16 + 1/16384 := by
  apply cell_of_sixteenth_power (r := nodes j) (j := j.val)
  all_goals fin_cases j <;> decide +kernel

end FrontierWitness
