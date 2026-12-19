import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The real exponent also covers h = 0. Taking logarithms gives a finite counting bound. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

theorem power_ratio (h : ℕ) :
    (2 : ℝ) ^ ((h : ℝ)^2 + 4 * (h : ℝ) - 1) =
      (2 : ℝ) ^ (h^2 + 4*h) / 2 := by
  have he : (h : ℝ)^2 + 4 * (h : ℝ) = ((h^2 + 4*h : ℕ) : ℝ) := by
    norm_num
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, he,
    Real.rpow_natCast]

theorem count_sqrt {h : ℕ} {H : ℝ}
    (hh : (2 : ℝ) ^ (h^2 + 4*h) / 2 < H) :
    (h : ℝ) + 2 < Real.sqrt (Real.log H / Real.log 2 + 5) := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← power_ratio h] at hh
  have he := Real.log_lt_log (Real.rpow_pos_of_pos h₂ _) hh
  rw [Real.log_rpow h₂] at he
  apply Real.lt_sqrt_of_sq_lt
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hlog]
  linarith only [he]

end Secondgen.Admission.OZDIAsym.OddDensity

end
