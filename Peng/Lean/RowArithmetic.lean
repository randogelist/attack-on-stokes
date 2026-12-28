import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import PengCore

/-! Algebraic inequalities for the prefix row estimate. -/
noncomputable section
namespace Peng.Critical.Row
open Finset

private theorem mono_cube {x y : ℝ} (hy : 0 ≤ y) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! hxy
  exact (not_lt.mpr h) (pow_lt_pow_left₀ hxy hy (by decide))

set_option maxHeartbeats 1500000 in
theorem kernel_poly {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    27 * (x^6 + x^3*y^3 + y^6)^3 ≤
    (3*y^4 + x^3*y + 2*x^4)^3 * (x^3 + y^3)^2 := by
  let d := y - x
  have hd : 0 ≤ d := sub_nonneg.mpr hy
  rw [← sub_nonneg]
  have hid : (3*y^4 + x^3*y + 2*x^4)^3 * (x^3 + y^3)^2 -
        27 * (x^6 + x^3*y^3 + y^6)^3 =
      x^4 * (135*x^14 + 1647*x^13*d + 8523*x^12*d^2 + 28012*x^11*d^3 +
        65811*x^10*d^4 + 117012*x^9*d^5 + 161851*x^8*d^6 + 176136*x^7*d^7 +
        150747*x^6*d^8 + 100405*x^5*d^9 + 50922*x^4*d^10 + 18936*x^3*d^11 +
        4842*x^2*d^12 + 756*x*d^13 + 54*d^14) := by
    have he : y = x + d := by unfold d; ring
    rw [he]
    ring
  rw [hid]
  positivity

theorem kernel_root {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : z^3 = x^3+y^3) :
    3 * (x^6 + x^3*y^3 + y^6) ≤ (3*y^4 + x^3*y + 2*x^4) * z^2 := by
  have hy0 := hx.trans hy
  apply mono_cube (by positivity)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz]
  exact_mod_cast kernel_poly hx hy

theorem step_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : y^3 = x^3 + 1) :
    1 / (3*y^4) ≤ 1 / x - 1 / y := by
  have hy := hx.trans_le hxy
  field_simp
  have h : x * (y^2 + x*y + x^2) ≤ 3*y^3 := by
    calc
      _ ≤ y * (y^2 + y*y + y^2) := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < y^2+x*y+x^2)).mp
  linear_combination h - 3*y^3*hc

theorem step_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : y^3 = x^3 + 1) :
    (1 / x^2 - 1 / y^2) / 2 ≤ 1 / (3*x^5) := by
  have hy := hx.trans_le hxy
  field_simp
  have h : 3*x^3*(x+y) ≤ 2*y^2*(y^2 + x*y + x^2) := by
    calc
      _ ≤ 3*x^3*(y+y) := by gcongr
      _ = 2*(x*y)*(x^2 + x*x + x^2) := by ring
      _ ≤ _ := by gcongr; nlinarith
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < y^2+x*y+x^2)).mp
  linear_combination h + 3*x^3*(x+y)*hc

theorem pow_three_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  gcongr

theorem crossing {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z^3 ≤ 2*y^3) :
    2 * x^3 * (1/(3*x^2*y^4) * (1 - x/y)) ≤ 1 / (4*x*z^2) := by
  have hy := hx.trans_le hxy
  have hp := hy.trans_le hyz
  have hz4 : z^4 ≤ (81/32)*y^4 := by
    apply mono_cube (by positivity)
    rw [← pow_mul, mul_comm 4 3, pow_mul]
    calc
      _ ≤ (2*y^3)^4 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 3]
        gcongr
        norm_num
  have hz1 : 1 - x/y ≤ 1 - x/z := by gcongr
  have hpol : 27*x^2*(z-x) ≤ 4*z^3 := by
    linear_combination mul_nonneg (sq_nonneg (2*z-3*x)) (by positivity : 0 ≤ z+3*x)
  calc
    _ ≤ 2 * x^3 * (1/(3*x^2*y^4) * (1 - x/z)) := by gcongr
    _ ≤ 2 * x^3 * ((81/32)/(3*x^2*z^4) * (1 - x/z)) := by
      have hh : 0 ≤ 1 - x/z := sub_nonneg.mpr ((div_le_one hp).mpr (hxy.trans hyz))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hh
      field_simp
      linarith
    _ ≤ _ := by field_simp; linarith

end Peng.Critical.Row
