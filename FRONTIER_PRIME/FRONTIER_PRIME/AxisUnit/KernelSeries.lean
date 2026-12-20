import FRONTIER_PRIME.AxisUnit.UnitIdentity

/-! The complex kernel is absolutely summable throughout the open strip.
The first sample provides a common summable denominator. -/

namespace FrontierPrime.AU
open TheEndOfRH UC
set_option autoImplicit false

variable {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}

private theorem power_series_at (h : AxisIdentity F) (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun i : ZeroIndex F =>
      (x : ℂ) ^ (zeroValue F i + 1) / (zeroValue F i * (zeroValue F i + 1))) := by
  refine Summable.of_norm_bounded ((zero_envelope h).1.mul_left (x ^ 2)) ?_
  intro i
  have hz : (zeroValue F i).re < 1 := i.1.property.1.2
  have hp : ‖(x : ℂ) ^ (zeroValue F i + 1)‖ ≤ x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx) _,
      Complex.add_re, Complex.one_re, ← Real.rpow_natCast x 2]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
  rw [norm_div, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hp (norm_nonneg _)

theorem kernel_summable_of_axis (h : AxisIdentity F) {v : ℕ} (hv : 2 ≤ v) :
    Summable (fun i : ZeroIndex F => kernel v (zeroValue F i)) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have he (x : ℝ) (hx : 1 ≤ x) :
      Summable (fun i : ZeroIndex F =>
        endpointDiff x (zeroValue F i) / (zeroValue F i * (zeroValue F i + 1))) := by
    simp only [endpointDiff, sub_div]
    exact (power_series_at h (x + 1) (by linarith)).sub (power_series_at h x hx)
  refine ((he (v : ℝ) hv').sub (he 1 le_rfl)).congr ?_
  intro i
  rw [kernel_endpoints (z := zeroValue F i) v i.1.property.1.1, mul_comm (zeroValue F i + 1), sub_div]

theorem complex_unit_of_axis (hm : 2 ≤ m) (hn : 1 ≤ n) (h : AxisIdentity F)
    {v : ℕ} (hv : 2 ≤ v) :
    (∑' i : ZeroIndex F, kernel v (zeroValue F i)).re =
      (v : ℝ) - 1 - arch (rCount m n) (cCount m n) v - psi m n v :=
  (Complex.hasSum_re (kernel_summable_of_axis h hv).hasSum).unique (unit_of_axis hm hn h v hv)

end FrontierPrime.AU
