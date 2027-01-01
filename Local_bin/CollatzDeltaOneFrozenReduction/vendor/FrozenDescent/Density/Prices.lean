/- Adapted from Level.Descent.Density.Prices by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Exponential
public import FrozenDescent.Density.SixForty

/-! Summable bounds for the three slopes. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset

private theorem small_geom {a b n : ℕ} (hab : a < b)
    (hc : a ^ n * b * 10 ^ 15 ≤ b ^ n * (b - a)) :
    ((a : ℝ) / b) ^ n / (1 - (a : ℝ) / b) ≤ 1 / 10 ^ 15 := by
  have h : (a : ℝ) < b := by exact_mod_cast hab
  have hb : (0 : ℝ) < b := lt_of_le_of_lt (by positivity) h
  have hh : (a : ℝ) ^ n * b * 10 ^ 15 ≤ (b : ℝ) ^ n * (b - a) := by
    rw [← Nat.cast_sub hab.le]
    exact_mod_cast hc
  have hp : 0 < 1 - (a : ℝ) / b := sub_pos.mpr ((div_lt_one hb).mpr h)
  rw [div_le_div_iff₀ hp (by positivity), div_pow]
  field_simp
  linarith

theorem far_bound (u : ℕ) :
    ∑ m ∈ Ico 21000 u, (↑(ballot 8 15 m).card : ℝ) / 2 ^ m ≤ 1 / 10 ^ 15 := by
  refine (geometric_cost (a := 8 / 7) (r := 4989 / 5000) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  exact small_geom (a := 4989) (b := 5000) (n := 21000) (by decide) (by decide +kernel)

theorem middle_bound (u : ℕ) :
    ∑ m ∈ Ico 2100 u, (↑(ballot 3 5 m).card : ℝ) / 2 ^ m ≤ 1 / 10 ^ 15 := by
  refine (geometric_cost (a := 3 / 2) (r := 981 / 1000) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  exact small_geom (a := 981) (b := 1000) (n := 2100) (by decide) (by decide +kernel)

theorem near_bound (u : ℕ) :
    ∑ m ∈ Ico 640 u, (↑(ballot 27 43 m).card : ℝ) / 2 ^ m ≤ 1298 / 10 ^ 14 := by
  refine (ballot_sum (by decide) 640 u).trans ?_
  unfold price
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact_mod_cast strict_640

end CollatzLocal.Descent
end
