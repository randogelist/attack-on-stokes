import OZDI_asym.Spine.Leading
import Mathlib.Analysis.SpecificLimits.Normed

/-! Comparison of a geometric scale times a fixed polynomial power. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

open Filter
open scoped Topology

private theorem base_pos (k : ℕ) : 0 < point k := by
  unfold point
  positivity

theorem scale_ne_zero (k d : ℕ) :
    ∀ᶠ r : ℕ in atTop, (point k : ℂ) ^ r * (r : ℂ) ^ d ≠ 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hk : (point k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (base_pos k).ne'
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  exact mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hr')

/-- A smaller base dominates any fixed power loss. For equal bases only
the difference of the two polynomial degrees matters. -/
theorem smaller_scale (k l j d : ℕ) (h : k < l ∨ (k = l ∧ j < d)) :
    Tendsto (fun r : ℕ => ((point l : ℂ) ^ r * (r : ℂ) ^ j) /
      ((point k : ℂ) ^ r * (r : ℂ) ^ d)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg (base_pos l).le, Complex.norm_of_nonneg (base_pos k).le]
  rcases h with hkl | ⟨heq, hj⟩
  · have hq : 0 ≤ point l / point k := div_nonneg (base_pos l).le (base_pos k).le
    have hq' : point l / point k < 1 :=
      (div_lt_one (base_pos k)).mpr (point_strictAnti hkl)
    refine squeeze_zero' ?_ ?_ (tendsto_pow_const_mul_const_pow_of_lt_one j hq hq')
    · exact Eventually.of_forall fun r => div_nonneg
        (mul_nonneg (pow_nonneg (base_pos l).le _) (by positivity))
        (mul_nonneg (pow_nonneg (base_pos k).le _) (by positivity))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      rw [← div_div, mul_comm (point l ^ r), mul_div_assoc, ← div_pow]
      exact div_le_self (mul_nonneg (by positivity) (pow_nonneg hq _))
        (one_le_pow₀ (Nat.one_le_cast.mpr hr))
  · subst l
    have ht : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ (d - j)) atTop (𝓝 0) := by
      simpa only [Nat.cast_pow] using tendsto_const_div_pow 1 (d - j) (by omega)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have he : (r : ℝ) ^ d = (r : ℝ) ^ j * (r : ℝ) ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hn := (mul_pos (pow_pos (base_pos k) r) (pow_pos hr' j)).ne'
    rw [he, ← mul_assoc, ← div_div, div_self hn]

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
