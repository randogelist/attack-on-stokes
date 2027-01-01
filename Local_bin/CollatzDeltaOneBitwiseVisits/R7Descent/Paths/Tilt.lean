-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Shade
public import R7Descent.Density.Octave

/-! A symmetric exponential tilt for the count of odd departures.
The exponent eight leaves room for the trit density. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {r t n c b : ℕ}

private theorem high_log {R : ℝ} (h : 1 ≤ R) :
    Real.log (1 + 1 / R) ≥ 1 / (R + 1) := by
  have hp : 0 < R := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + 1 / R))
  rw [Real.log_inv, show (1 + 1 / R)⁻¹ = R / (R + 1) by field_simp] at hh
  linarith only [hh, show R / (R + 1) + 1 / (R + 1) = 1 by field_simp]

private theorem tilt_gap {R T C : ℝ} (hr : 1 ≤ R) (ht : 0 ≤ T) (hc : 0 ≤ C)
    (h : (R + 2) * T ≤ 2 * R * C) :
    T / (4 * R ^ 2) + T * Real.log ((1 + (1 + 1 / R)) / 2) ≤ C * Real.log (1 + 1 / R) := by
  have hp : 0 < R := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1 + (1 + 1 / R)) / 2 by positivity)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hl ht) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (high_log hr) hc)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hp.le, mul_le_mul_of_nonneg_right hr ht]

private theorem tilt_large (hr : 1 ≤ r) (ht : n ≤ 2 * r * t) (hr4 : r ^ 4 ≤ n)
    (hn : 2 ^ 72 ≤ n) :
    (n : ℝ) ^ 8 ≤ Real.exp ((t : ℝ) / (4 * (r : ℝ) ^ 2)) := by
  have nr : (2 : ℝ) ^ 72 ≤ n := by exact_mod_cast hn
  have h4 : (r : ℝ) ^ 4 ≤ n := by exact_mod_cast hr4
  have h0 : 0 < n := by omega
  have h1 : (512 * (r : ℝ) ^ 3) ^ 8 ≤ (n : ℝ) ^ 7 := by
    have hh := mul_le_mul nr (pow_le_pow_left₀ (by positivity) h4 6)
      (by positivity) (Nat.cast_nonneg n)
    convert hh using 1 <;> ring
  have hh : (n : ℝ) ≤ ((t : ℝ) / (4 * r ^ 2) / 64) ^ 8 := by
    calc
      _ ≤ ((n : ℝ) / (512 * r ^ 3)) ^ 8 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans_eq (by ring)
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hc : (n : ℝ) ≤ 2 * r * t := by exact_mod_cast ht
        field_simp
        linarith only [hc]
  have h := hh.trans (pow_le_pow_left₀ (by positivity)
    (show (t : ℝ) / (4 * r ^ 2) / 64 ≤ Real.exp ((t : ℝ) / (4 * r ^ 2) / 64) by
      linarith only [Real.add_one_le_exp ((t : ℝ) / (4 * r ^ 2) / 64)]) 8)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg n) h 8).trans_eq ?_
  rw [← pow_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def tilt (r : ℕ) : ℝ := 1 + 1 / (r : ℝ)
noncomputable def price (r t : ℕ) : ℝ := ((1 + tilt r) / 2) ^ t

theorem upper_price (hr : 1 ≤ r) (ht : n ≤ 2 * r * t) (hr4 : r ^ 4 ≤ n)
    (hn : 2 ^ 72 ≤ n) (hc : (r + 2) * t ≤ 2 * r * c) :
    (n : ℝ) ^ 8 * price r t ≤ tilt r ^ c := by
  have a : 0 < tilt r := by unfold tilt; positivity
  have b : 0 < price r t := by unfold price; positivity
  refine (mul_le_mul_of_nonneg_right (tilt_large hr ht hr4 hn) b.le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) b.ne',
    Real.log_exp, price, Real.log_pow, Real.log_pow]
  exact tilt_gap (by exact_mod_cast hr) (Nat.cast_nonneg t)
    (Nat.cast_nonneg c) (by exact_mod_cast hc)

end CollatzLocal.Power
end
