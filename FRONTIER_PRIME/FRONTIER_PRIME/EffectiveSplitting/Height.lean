import FRONTIER_PRIME.Spine.Kummer

/-! Uniform bounds for the endpoint of the split-prime window and the
product of the two moduli. -/

set_option autoImplicit false

namespace FrontierPrime.ES

private theorem multiplier_height {X m : ℕ} (hx : 0 < (X : ℝ))
    (hl : 4 ≤ Real.log (X : ℝ)) (hm : eligible X m) :
    (m : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hm' : (m : ℝ) ≤ (topM X : ℝ) := by exact_mod_cast hm.2.1
  have htop : (topM X : ℝ) ≤ Real.sqrt (Real.log (2 * (X : ℝ))) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  refine (hm'.trans htop).trans ?_
  apply (Real.sqrt_le_left (show 0 ≤ 2 * Real.log (X : ℝ) by linarith)).mpr
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (Real.log (X : ℝ) - 1)]

private theorem fourth_power_height {x L y : ℝ} (hl : 4 ≤ L)
    (hle : L ≤ x - 1) (hy : y ≤ 6 * x * L) : 2 * y ≤ x ^ 4 := by
  have hx5 : 5 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have h12 : 12 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 5)]
  have hlx : L ≤ x := by linarith
  calc
    2 * y ≤ 2 * (6 * x * L) := mul_le_mul_of_nonneg_left hy (by norm_num)
    _ ≤ 2 * (6 * x * x) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlx (show 0 ≤ 6 * x by positivity)) (by norm_num)
    _ = 12 * x ^ 2 := by ring
    _ ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg x)
    _ = x ^ 4 := by ring

/-- Both logarithms are bounded by the logarithm of the same fourth power. -/
theorem window_height {X m n : ℕ} (hX : 1 ≤ X) (hl : 4 ≤ Real.log (X : ℝ))
    (hm : eligible X m) (hn : 1 ≤ n) (hnx : n ^ 10 ≤ X) :
    (m : ℝ) ≤ 2 * Real.log (X : ℝ) ∧
    ((m * (2 * X) + 1 : ℕ) : ℝ) ≤ 6 * (X : ℝ) * Real.log (X : ℝ) ∧
    Real.log (2 * ((m * (2 * X) + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (X : ℝ) ∧
    Real.log (2 * (m : ℝ) * (n : ℝ)) ≤ 4 * Real.log (X : ℝ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hm0 : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hm.1)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmx := multiplier_height hx hl hm
  have hle := Real.log_le_sub_one_of_pos hx
  let Y : ℝ := ((m * (2 * X) + 1 : ℕ) : ℝ)
  have hcast : Y = (m : ℝ) * (2 * (X : ℝ)) + 1 := by simp [Y]
  have hy : Y ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_right hmx hx.le
    have hlow := mul_le_mul_of_nonneg_left hl hx.le
    nlinarith only [hmul, hlow, hle, hl]
  have hypos : 0 < 2 * Y := by
    rw [hcast]
    positivity
  have hlog := Real.log_le_log hypos (fourth_power_height hl hle hy)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hn10 : n ≤ n ^ 10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : (1 : ℕ) ≤ 10)
  have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hn10.trans hnx)
  have hmn : 2 * (m : ℝ) * (n : ℝ) ≤ 2 * Y := by
    rw [hcast]
    nlinarith only [mul_le_mul_of_nonneg_left hnX hm0.le, mul_nonneg hm0.le hx.le]
  have hmnpos : 0 < 2 * (m : ℝ) * (n : ℝ) := mul_pos (mul_pos (by norm_num) hm0) hn0
  exact ⟨hmx, hy, hlog, (Real.log_le_log hmnpos hmn).trans hlog⟩

end FrontierPrime.ES
