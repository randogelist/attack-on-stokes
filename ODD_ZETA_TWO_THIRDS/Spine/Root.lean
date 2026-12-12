import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace OddZetaTwoThirds

/-- BX10. Recover the real cube-root bound [T] from the cubed estimate [T′]. -/
theorem root_count {N : ℕ} {a : ℝ} (hN : 10^22 ≤ N) (ha : 0 ≤ a)
    (hc : ((8 * (10 : ℝ)^9) * a)^3 * Real.log (N : ℝ) ≥ (N : ℝ)^2) :
    (1 / (8 * (10 : ℝ)^9)) * (((N : ℝ)^2 / Real.log (N : ℝ)) ^ ((1 : ℝ) / 3)) ≤ a := by
  have hNreal : (10 : ℝ)^22 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10^22) hNreal)
  have hk : 0 < 8 * (10 : ℝ)^9 := by norm_num
  have hcube : (N : ℝ)^2 / Real.log (N : ℝ) ≤ ((8 * (10 : ℝ)^9) * a)^3 :=
    (div_le_iff₀ hlog).mpr hc
  simp only [one_div]
  rw [inv_mul_le_iff₀ hk]
  calc
    ((N : ℝ)^2 / Real.log (N : ℝ)) ^ (3 : ℝ)⁻¹ ≤
        (((8 * (10 : ℝ)^9) * a)^3) ^ (3 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hlog.le) hcube (by norm_num)
    _ = (8 * (10 : ℝ)^9) * a := by
      simpa only [Nat.cast_ofNat] using
        Real.pow_rpow_inv_natCast (mul_nonneg hk.le ha) (by decide : (3 : ℕ) ≠ 0)

end OddZetaTwoThirds
