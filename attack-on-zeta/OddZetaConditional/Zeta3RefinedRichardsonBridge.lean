import OddZetaConditional.Zeta3RefinedEnclosureBridge
import OddZetaConditional.Zeta3RichardsonBridge
import Mathlib.Data.Rat.Lemmas

/-!
# Positive uncorrected Richardson errors from the refined enclosure

The refined enclosure passed both assigned native workers at source
27cc8a46ca221e8a2264b669e6b19f20bec719fc. This bridge reuses the existing
rational Richardson readout, (16*r_(2*n)-r_n)/15, without changing it.

The sharper endpoints prove that this uncorrected readout is already
strictly below the actual zeta value at every positive order, with error
less than 4/(15*n^5). Its denominator divides fifteen times the least
common multiple of the two original reduced denominators.

No growth bound for those denominators or irrationality premise is used.

PREPARED_SOURCE: static preparation only; native acceptance of this
new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3RefinedRichardsonBridge

open Zeta3RichardsonBridge (richardson richardson_cast)

private theorem actual_error_identity (n : ℕ) :
    oddZeta 1 - (richardson n : ℝ) =
      (16 * (oddZeta 1 - (determinantRoot 3 (2 * n) : ℝ)) -
        (oddZeta 1 - (determinantRoot 3 n : ℝ))) / 15 := by
  rw [richardson_cast]
  unfold Zeta3RichardsonEdge.richardson
  ring

private theorem lower_endpoint_identity (x : ℝ) (hx : 0 < x) :
    (16 * (1 / ((2 * x + 1) ^ 2 * (2 * x + 2) ^ 2)) -
        1 / (x * (x + 1) ^ 2 * (x + 2))) / 15 =
      (4 * x - 1) / (15 * x * (x + 1) ^ 2 * (x + 2) * (2 * x + 1) ^ 2) := by
  have h1 : 0 < x + 1 := by positivity
  have h2 : 0 < x + 2 := by positivity
  have h21 : 0 < 2 * x + 1 := by positivity
  have h22 : 0 < 2 * x + 2 := by positivity
  field_simp [hx.ne', h1.ne', h2.ne', h21.ne', h22.ne'] <;> ring

private theorem upper_endpoint_identity (x : ℝ) (hx : 0 < x) :
    (16 * (1 / ((2 * x) * (2 * x + 1) ^ 2 * (2 * x + 2))) -
        1 / ((x + 1) ^ 2 * (x + 2) ^ 2)) / 15 =
      (16 * x ^ 2 + 31 * x + 16) /
        (15 * x * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2) := by
  have h1 : 0 < x + 1 := by positivity
  have h2 : 0 < x + 2 := by positivity
  have h21 : 0 < 2 * x + 1 := by positivity
  have h22 : 0 < 2 * x + 2 := by positivity
  field_simp [hx.ne', h1.ne', h2.ne', h21.ne', h22.ne'] <;> ring

/-- Exact strict error endpoints for the unchanged Richardson readout. -/
theorem richardson_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    (4 * (n : ℝ) - 1) /
        (15 * (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) *
          (2 * (n : ℝ) + 1) ^ 2) <
      oddZeta 1 - (richardson n : ℝ) ∧
    oddZeta 1 - (richardson n : ℝ) <
      (16 * (n : ℝ) ^ 2 + 31 * (n : ℝ) + 16) /
        (15 * (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2 *
          (2 * (n : ℝ) + 1) ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := Zeta3RefinedEnclosureBridge.zeta3_error_bounds n hn
  have h2 := Zeta3RefinedEnclosureBridge.zeta3_error_bounds (2 * n) (by omega)
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast] at h2
  constructor
  · rw [← lower_endpoint_identity (n : ℝ) hnR, actual_error_identity]
    linarith only [h1.2, h2.1]
  · rw [← upper_endpoint_identity (n : ℝ) hnR, actual_error_identity]
    linarith only [h1.1, h2.2]

/-- The uncorrected rational readout is strictly below zeta(3), at every
positive order. No additional rational correction is needed. -/
theorem richardson_error_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < oddZeta 1 - (richardson n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : 0 < (n : ℝ) := by linarith only [hn1]
  have hnum : 0 < 4 * (n : ℝ) - 1 := by linarith only [hn1]
  have hlower : 0 < (4 * (n : ℝ) - 1) /
      (15 * (n : ℝ) * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) *
        (2 * (n : ℝ) + 1) ^ 2) := div_pos hnum (by positivity)
  exact lt_trans hlower (richardson_error_bounds n hn).1

private theorem upper_endpoint_lt_quintic (x : ℝ) (hx : 0 < x) :
    (16 * x ^ 2 + 31 * x + 16) /
        (15 * x * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2) <
      4 / (15 * x ^ 5) := by
  have h1 : 0 < x + 1 := by positivity
  have h2 : 0 < x + 2 := by positivity
  have h21 : 0 < 2 * x + 1 := by positivity
  have hidentity :
      4 / (15 * x ^ 5) -
        (16 * x ^ 2 + 31 * x + 16) /
          (15 * x * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2) =
      (81 * x ^ 5 + 292 * x ^ 4 + 424 * x ^ 3 + 308 * x ^ 2 + 112 * x + 16) /
        (15 * x ^ 5 * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2) := by
    field_simp [hx.ne', h1.ne', h2.ne', h21.ne'] <;> ring
  have hp : 0 <
      (81 * x ^ 5 + 292 * x ^ 4 + 424 * x ^ 3 + 308 * x ^ 2 + 112 * x + 16) /
        (15 * x ^ 5 * (x + 1) ^ 2 * (x + 2) ^ 2 * (2 * x + 1) ^ 2) := by
    positivity
  rw [← hidentity] at hp
  exact sub_pos.mp hp

/-- The positive uncorrected error is strictly smaller than 4/(15*n^5). -/
theorem richardson_error_lt (n : ℕ) (hn : 1 ≤ n) :
    oddZeta 1 - (richardson n : ℝ) < 4 / (15 * (n : ℝ) ^ 5) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact lt_trans (richardson_error_bounds n hn).2
    (upper_endpoint_lt_quintic (n : ℝ) hnR)

/-- Denominator clearing uses only the two source denominators and 15.
This divisibility statement holds at order zero as well. -/
theorem richardson_den_dvd (n : ℕ) :
    (richardson n).den ∣
      15 * Nat.lcm (determinantRoot 3 n).den (determinantRoot 3 (2 * n)).den := by
  let a : ℚ := determinantRoot 3 n
  let b : ℚ := determinantRoot 3 (2 * n)
  change (((16 : ℚ) * b - a) / 15).den ∣ 15 * Nat.lcm a.den b.den
  have h16 : ((16 : ℚ) * b).den ∣ b.den := by
    simpa using Rat.mul_den_dvd (16 : ℚ) b
  have hsub : ((16 : ℚ) * b - a).den ∣ Nat.lcm a.den b.den :=
    (Rat.sub_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (h16.trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _))
  have hInv : ((15 : ℚ)⁻¹).den = 15 :=
    Rat.inv_natCast_den_of_pos (a := 15) (by decide)
  have hdiv := Rat.mul_den_dvd ((16 : ℚ) * b - a) ((15 : ℚ)⁻¹)
  rw [hInv] at hdiv
  rw [div_eq_mul_inv]
  rcases hsub with ⟨c, hc⟩
  refine hdiv.trans ⟨c, ?_⟩
  rw [hc]
  ring

end AttackOnZeta.Zeta3RefinedRichardsonBridge
