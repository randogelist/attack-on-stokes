import FRONTIER_PRIME.UniformChebotarev.Poisson

/-! Sum the bounds at the real sampling points with harmonic weights. -/

namespace FrontierPrime.UC
set_option autoImplicit false

theorem log_scale {v : ℕ} (hv : 2 ≤ v) : 1 ≤ Real.log (2 * (v : ℝ)) := by
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  apply (Real.le_log_iff_exp_le (by linarith : 0 < 2 * (v : ℝ))).mpr
  linarith [Real.exp_one_lt_three]

theorem poisson_sum {ι : Type} (S : Finset ι) (z : ι → ℂ) {v : ℕ} (hv : 2 ≤ v)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j ∈ Finset.Icc 1 v, ∑ i ∈ S, poisson j (z i) ≤ B) :
    (∑ i ∈ S, ∑ j ∈ Finset.Icc 1 v, poisson j (z i) / (j : ℝ)) ≤
      2 * Real.log (2 * (v : ℝ)) * B := by
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hlog : Real.log (v : ℝ) ≤ Real.log (2 * (v : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hh : (∑ j ∈ Finset.Icc 1 v, (j : ℝ)⁻¹) ≤ 1 + Real.log (v : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log v
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 v, (j : ℝ)⁻¹ * B := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.sum_div, mul_comm _ B, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.Icc 1 v, (j : ℝ)⁻¹) * B := by rw [Finset.sum_mul]
    _ ≤ 2 * Real.log (2 * (v : ℝ)) * B :=
      mul_le_mul_of_nonneg_right (hh.trans (by linarith [log_scale hv])) hb

end FrontierPrime.UC
