import FRONTIER_PRIME.UniformChebotarev.PoissonSum

/-! Lower bounds on the existing error scale, including the first height. -/

namespace FrontierPrime.UC
open ES
set_option autoImplicit false

theorem degree_ge_one (m n : ℕ) : 1 ≤ degreeK m n := by
  unfold degreeK
  exact Module.finrank_pos

theorem degree_real_ge_one (m n : ℕ) : (1 : ℝ) ≤ degreeK m n := by
  exact_mod_cast degree_ge_one m n

theorem error_floor (m n : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    Real.sqrt (v : ℝ) * ((degreeK m n : ℝ) * Real.log (2 * (v : ℝ))) ≤ errorSize m n v := by
  have hl := log_scale hv
  have hL : 0 ≤ Real.log (2 * (v : ℝ)) := zero_le_one.trans hl
  have hδ := logDisc_nonneg m n
  unfold errorSize
  exact mul_le_mul (le_mul_of_one_le_right (Real.sqrt_nonneg _) hl)
    (le_add_of_nonneg_left hδ) (mul_nonneg (Nat.cast_nonneg _) hL) (by positivity)

theorem error_log (m n : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    (degreeK m n : ℝ) * Real.log (2 * (v : ℝ)) ≤ errorSize m n v := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (v : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ v by exact_mod_cast (show 1 ≤ v by omega))
  have hl : 0 ≤ Real.log (2 * (v : ℝ)) := zero_le_one.trans (log_scale hv)
  exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hl) h1).trans
    (error_floor m n hv)

theorem error_one (m n : ℕ) {v : ℕ} (hv : 2 ≤ v) : 1 ≤ errorSize m n v :=
  (log_scale hv).trans ((le_mul_of_one_le_left (zero_le_one.trans (log_scale hv))
    (degree_real_ge_one m n)).trans (error_log m n hv))

end FrontierPrime.UC
