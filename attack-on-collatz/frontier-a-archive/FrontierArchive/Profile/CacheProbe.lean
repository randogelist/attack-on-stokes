import FrontierArchive.Profile.FocusedImports

/-! Import/API and tactic-execution preflight, run before the project modules. -/

open Filter
open scoped BigOperators Topology

#check Nat.find_spec
#check Nat.find_min
#check Nat.find_min'
#check exists_nat_gt
#check harmonic_succ
#check harmonic_le_one_add_log
#check log_add_one_le_harmonic
#check Real.eulerMascheroniConstant
#check Real.tendsto_harmonic_sub_log
#check Real.tendsto_log_atTop
#check Real.log_pow
#check tendsto_natCast_atTop_atTop
#check tendsto_pow_atTop_atTop_of_one_lt
#check tendsto_pow_atTop_nhds_zero_of_lt_one
#check tendsto_inv_atTop_nhds_zero_nat
#check Finset.sum_le_sum_of_subset_of_nonneg

example (n : ℕ) (hn : 0 < n) : n ≠ 0 := by omega

example : (2 : ℚ) + 3 = 5 := by norm_num

example (x : ℝ) (h : x < 1) : x < 2 := by linarith

example (x : ℝ) : 0 ≤ x ^ 2 := by nlinarith [sq_nonneg x]

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

example (x : ℝ) (hx : x ≠ 0) : (x + 1) / x = 1 + 1 / x := by
  field_simp [hx]

example (n : ℕ) : 0 ≤ (n : ℝ) := by
  exact_mod_cast Nat.zero_le n

example (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
  push_cast
  rfl

example (x : ℝ) (hx : 0 < x) : 0 < x + 1 := by positivity

example (n : ℕ) : (0 : ℝ) ≤ (if n = 0 then 0 else 1) := by
  split_ifs <;> norm_num

example : ∀ᶠ n : ℕ in atTop, 0 ≤ n := by
  filter_upwards [eventually_ge_atTop (0 : ℕ)] with n hn
  exact hn
