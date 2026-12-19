import OZDI_asym.FixedOdd.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint comparisons for the real kernel on a unit interval. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

private theorem cell_fourth (x : ℝ) (hx : 1 ≤ x) :
    (x + 1) ^ 4 ≤ x ^ 4 + 16 * x ^ 3 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  apply sub_nonneg.mp
  rw [show x ^ 4 + 16 * x ^ 3 - (x + 1) ^ 4 =
    (x - 1) * (11 * x ^ 2 + 5 * x + 1) + x ^ 3 by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx) (by positivity)) (pow_nonneg hx0 _)

/-- The same fourth-power estimate controls the errors at both endpoints.
The lower bound on the derivative order is retained for the moment interface. -/
theorem cell_bounds (n : ℕ) (hn : 20 ≤ n) (m t : ℝ) (hm : 1 ≤ m)
    (hmt : m ≤ t) (htm : t ≤ m + 1) :
    kernel n 2 m ≤ kernel n 2 t + 16 * kernel n 3 t ∧
      kernel n 2 t - 16 * kernel n 3 t ≤ kernel n 2 (m + 1) := by
  clear hn
  have ht : 1 ≤ t := hm.trans hmt
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp0 : 0 < m + 1 := ht0.trans_le htm
  have hu : t ^ 4 ≤ (t + 16) * m ^ 3 := by
    calc
      t ^ 4 ≤ (m + 1) ^ 4 := pow_le_pow_left₀ ht0.le htm _
      _ ≤ m ^ 4 + 16 * m ^ 3 := cell_fourth m hm
      _ = (m + 16) * m ^ 3 := by ring
      _ ≤ (t + 16) * m ^ 3 :=
        mul_le_mul_of_nonneg_right (add_le_add hmt le_rfl) (pow_nonneg hm0.le _)
  have hl : (t - 16) * (m + 1) ^ 3 ≤ t ^ 4 := by
    rw [sub_mul]
    apply sub_le_iff_le_add.mpr
    calc
      t * (m + 1) ^ 3 ≤ (m + 1) * (m + 1) ^ 3 :=
        mul_le_mul_of_nonneg_right htm (pow_nonneg hp0.le _)
      _ = (m + 1) ^ 4 := by ring
      _ ≤ (t + 1) ^ 4 := pow_le_pow_left₀ hp0.le (add_le_add hmt le_rfl) _
      _ ≤ t ^ 4 + 16 * t ^ 3 := cell_fourth t ht
      _ ≤ t ^ 4 + 16 * (m + 1) ^ 3 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht0.le htm _) (by positivity))
  have hmid : kernel n 2 t = (Real.log t) ^ n * t / t ^ 4 := by
    change (Real.log t) ^ n / t ^ 3 = _
    rw [show t ^ 4 = t ^ 3 * t from pow_succ t 3, mul_div_mul_right _ _ ht0.ne']
  have hplus : kernel n 2 t + 16 * kernel n 3 t =
      (Real.log t) ^ n * (t + 16) / t ^ 4 := by
    rw [hmid]
    change (Real.log t) ^ n * t / t ^ 4 + 16 * ((Real.log t) ^ n / t ^ 4) = _
    simp only [div_eq_mul_inv]
    ring
  have hminus : kernel n 2 t - 16 * kernel n 3 t =
      (Real.log t) ^ n * (t - 16) / t ^ 4 := by
    rw [hmid]
    change (Real.log t) ^ n * t / t ^ 4 - 16 * ((Real.log t) ^ n / t ^ 4) = _
    simp only [div_eq_mul_inv]
    ring
  have hlog : 0 ≤ (Real.log t) ^ n := pow_nonneg (Real.log_nonneg ht) _
  rw [hplus, hminus]
  constructor
  · change (Real.log m) ^ n / m ^ 3 ≤ _
    apply (div_le_div_iff₀ (pow_pos hm0 3) (pow_pos ht0 4)).mpr
    calc
      (Real.log m) ^ n * t ^ 4 ≤ (Real.log t) ^ n * t ^ 4 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg hm) (Real.log_le_log hm0 hmt) n)
          (pow_nonneg ht0.le _)
      _ ≤ (Real.log t) ^ n * ((t + 16) * m ^ 3) := mul_le_mul_of_nonneg_left hu hlog
      _ = (Real.log t) ^ n * (t + 16) * m ^ 3 := (mul_assoc _ _ _).symm
  · change _ ≤ (Real.log (m + 1)) ^ n / (m + 1) ^ 3
    apply (div_le_div_iff₀ (pow_pos ht0 4) (pow_pos hp0 3)).mpr
    calc
      (Real.log t) ^ n * (t - 16) * (m + 1) ^ 3 =
          (Real.log t) ^ n * ((t - 16) * (m + 1) ^ 3) := mul_assoc _ _ _
      _ ≤ (Real.log t) ^ n * t ^ 4 := mul_le_mul_of_nonneg_left hl hlog
      _ ≤ (Real.log (m + 1)) ^ n * t ^ 4 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg ht) (Real.log_le_log ht0 htm) n)
          (pow_nonneg ht0.le _)

end Secondgen.Admission.FixedOdd

end
