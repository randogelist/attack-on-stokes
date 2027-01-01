/- Adapted from Level.Descent.Density.EdgeCost by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Octave

/-! Two rational deviations and their prices. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzLocal.Rival

noncomputable def r : ℝ := 127 / 125
noncomputable def u : ℝ := 15877 / 15875

theorem r_one : 1 ≤ r := by norm_num [r]
theorem u_one : 1 ≤ u := by norm_num [u]
theorem u_le_r : u ≤ r := by norm_num [r, u]
theorem r_pos : 0 < r := by norm_num [r]
theorem u_pos : 0 < u := by norm_num [u]

private theorem price_nat {m n c : ℕ}
    (hc : 15877 ^ m * c * 125 ^ n ≤ 15875 ^ m * 127 ^ n) :
    u ^ m * c ≤ r ^ n := by
  unfold u r
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (127 ^ n)]
  exact_mod_cast hc

theorem right_price :
    u ^ 238000 * (10 : ℝ) ^ 14 ≤ r ^ 3988 := by
  have h := price_nat (m := 59500) (n := 997) (c := 4000) (by decide +kernel)
  have hc : (10 : ℝ) ^ 14 ≤ (↑(4000 : ℕ) : ℝ) ^ 4 := by norm_num
  have hu := u_pos
  calc
    _ ≤ u ^ 238000 * (↑(4000 : ℕ) : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (u ^ 59500 * (↑(4000 : ℕ) : ℝ)) ^ 4 := by rw [mul_pow, ← pow_mul]
    _ ≤ (r ^ 997) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
    _ = _ := (pow_mul r 997 4).symm

theorem left_price :
    u ^ 218000 * (10 : ℝ) ^ 12 ≤ r ^ 3520 := by
  have h := price_nat (m := 54500) (n := 880) (c := 1000) (by decide +kernel)
  have hu := u_pos
  calc
    _ = (u ^ 54500 * (↑(1000 : ℕ) : ℝ)) ^ 4 := by
      rw [mul_pow, ← pow_mul]
      exact congrArg (u ^ 218000 * ·) (by norm_num)
    _ ≤ (r ^ 880) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
    _ = _ := (pow_mul r 880 4).symm

end CollatzLocal.Descent
end
