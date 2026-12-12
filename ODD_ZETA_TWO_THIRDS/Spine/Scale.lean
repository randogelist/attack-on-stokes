import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OddZetaTwoThirds

/-- BX10. The count bound at scale 16 makes 4 A an eligible integer.
The same bound at scale 4 A then forces its size condition to fail. -/
theorem scale_to_count (N A : ℕ) (hN : 10^22 ≤ N)
    (h : ∀ r : ℕ, 16 ≤ r →
      (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
      r < 4 * A) :
    ((8 * (10 : ℝ)^9) * (A : ℝ))^3 * Real.log (N : ℝ) ≥ (N : ℝ)^2 := by
  have hNreal : (10 : ℝ)^22 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := le_trans (by norm_num : (1 : ℝ) ≤ 10^22) hNreal
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    apply (Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hN₁)).2
    exact Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 10^22).trans hNreal)
  have hs : (N : ℝ)^2 ≤ (2 * (N : ℝ) + 1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hN₁]) 2
  have h16 : 16 < 4 * A := by
    apply h 16 le_rfl
    push_cast
    calc
      (10 : ℝ)^26 * 16^3 * Real.log 16 ≤ (10 : ℝ)^26 * 16^3 * 16 :=
        mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (by positivity)
      _ ≤ ((10 : ℝ)^22)^2 := by norm_num
      _ ≤ (N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hNreal 2
      _ ≤ _ := hs
  have hfail : (2 * (N : ℝ) + 1)^2 <
      (10 : ℝ)^26 * (4 * (A : ℝ))^3 * Real.log (4 * (A : ℝ)) := by
    apply lt_of_not_ge
    intro hadm
    exact (lt_irrefl (4 * A)) (h (4 * A) h16.le (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hadm))
  change (N : ℝ)^2 ≤ ((8 * (10 : ℝ)^9) * (A : ℝ))^3 * Real.log (N : ℝ)
  rcases le_total (4 * (A : ℝ)) (N : ℝ) with hsmall | hbig
  · have hpos : 0 < 4 * (A : ℝ) := by
      have h16real : (16 : ℝ) < 4 * (A : ℝ) := by exact_mod_cast h16
      exact lt_trans (by norm_num : (0 : ℝ) < 16) h16real
    calc
      (N : ℝ)^2 ≤ (2 * (N : ℝ) + 1)^2 := hs
      _ ≤ (10 : ℝ)^26 * (4 * (A : ℝ))^3 * Real.log (4 * (A : ℝ)) := hfail.le
      _ ≤ (10 : ℝ)^26 * (4 * (A : ℝ))^3 * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos hsmall) (by positivity)
      _ = ((10 : ℝ)^26 * 4^3) * ((A : ℝ)^3 * Real.log (N : ℝ)) := by ring
      _ ≤ (8 * (10 : ℝ)^9)^3 * ((A : ℝ)^3 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (by positivity) (zero_le_one.trans hlog))
      _ = ((8 * (10 : ℝ)^9) * (A : ℝ))^3 * Real.log (N : ℝ) := by ring
  · have hscaled : (N : ℝ) ≤ (8 * (10 : ℝ)^9) * (A : ℝ) :=
      hbig.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    calc
      (N : ℝ)^2 ≤ (N : ℝ)^2 * (N : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hN₁
      _ = (N : ℝ)^3 := by ring
      _ ≤ ((8 * (10 : ℝ)^9) * (A : ℝ))^3 := pow_le_pow_left₀ (by positivity) hscaled 3
      _ ≤ ((8 * (10 : ℝ)^9) * (A : ℝ))^3 * Real.log (N : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlog

end OddZetaTwoThirds
