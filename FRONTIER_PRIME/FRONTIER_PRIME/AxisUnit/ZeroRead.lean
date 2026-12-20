import FRONTIER_PRIME.UniformChebotarev.KernelTail
import FRONTIER_PRIME.AxisUnit.Defs

/-!
# Recovering a zero's unit average from its profile

On positive real inputs the reciprocal in the profile changes the sign
of the complex exponent. Multiplication by the fourth power then gives
the exponent z + 1 in the endpoint formula.
-/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem scaled_cpow (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ (4 : ℕ) * ((x⁻¹ : ℝ) : ℂ) ^ ((3 : ℂ) - z) =
      (x : ℂ) ^ (z + 1) := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hx.le,
    ← div_eq_mul_inv, ← Complex.cpow_ofNat (x : ℂ) 4, ← Complex.cpow_sub _ _ hne]
  rw [show (4 : ℂ) - (3 - z) = z + 1 by ring]

private theorem zero_height (x : ℝ) (hx : 0 < x) (z : ℂ) :
    atHeight (zeroProfile z) x = ((x : ℂ) ^ (z + 1) / (z * (z + 1))).re := by
  unfold atHeight zeroProfile
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, ← mul_div_assoc, scaled_cpow x hx z]

private theorem zero_increment (x : ℝ) (hx : 0 < x) (z : ℂ) :
    atHeight (zeroProfile z) (x + 1) - atHeight (zeroProfile z) x =
      (UC.endpointDiff x z / (z * (z + 1))).re := by
  rw [zero_height (x + 1) (by positivity) z, zero_height x hx z]
  unfold UC.endpointDiff
  rw [sub_div, Complex.sub_re]

theorem zero_read (v : ℕ) (hv : 2 ≤ v) {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z) :
    readout v (zeroProfile z) = (UC.kernel v z).re := by
  have hvR : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hone := zero_increment 1 zero_lt_one z
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hone
  rw [UC.kernel_endpoints v hz.1, mul_comm (z + 1) z, sub_div, Complex.sub_re]
  unfold readout
  rw [zero_increment (v : ℝ) hvR z, hone]

theorem zero_bound {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |zeroProfile z t| ≤ 1 / ‖z * (z + 1)‖ := by
  have hpos : 0 < ((3 : ℂ) - z).re := by
    rw [Complex.sub_re, Complex.re_ofNat]
    linarith only [hz.2]
  unfold zeroProfile
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_nonneg ht.1 hpos.ne']
  exact div_le_div_of_nonneg_right (Real.rpow_le_one ht.1 ht.2 hpos.le) (norm_nonneg _)

end FrontierPrime.AU
