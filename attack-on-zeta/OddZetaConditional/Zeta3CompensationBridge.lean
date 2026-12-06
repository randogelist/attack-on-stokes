import OddZetaConditional.Zeta3ErrorEnvelopeEdge
import Mathlib.Data.Rat.Lemmas

/-!
# One-root rational compensation with controlled denominator

Adding 1/n^4 to the actual determinant root turns its admitted normalized
deficit into a strictly positive upper-approximation error below 6/n^5.
The independent rational-denominator theorems bound the new denominator
by the least common multiple of the old denominator and n^4.

This bridge uses the admitted error-envelope edge and existing pinned
Mathlib rational arithmetic. It does not import the new asymptotic
bridge, use a second root, or assume arithmetic cofinality.

PREPARED_SOURCE: native acceptance of this new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3CompensationBridge

/-- A rational upper approximant formed from one actual determinant root. -/
def upperCompensated (n : ℕ) : ℚ :=
  determinantRoot 3 n + 1 / (n : ℚ) ^ 4

theorem upperCompensated_cast (n : ℕ) :
    (upperCompensated n : ℝ) =
      (determinantRoot 3 n : ℝ) + 1 / (n : ℝ) ^ 4 := by
  simp only [upperCompensated, Rat.cast_add, Rat.cast_div, Rat.cast_one,
    pow_succ, pow_zero, Rat.cast_mul, Rat.cast_natCast]

/-- The compensated error is exactly the normalized deficit divided
by n^4; this scaled form avoids division in the deficit itself. -/
theorem upperCompensated_scaled_identity (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 4 * ((upperCompensated n : ℝ) - oddZeta 1) =
      1 - Zeta3ErrorEnvelopeEdge.scaledError n := by
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  rw [upperCompensated_cast]
  unfold Zeta3ErrorEnvelopeEdge.scaledError
  field_simp [hnR] <;> ring

/-- The actual compensated rational lies strictly above zeta(3), with
a quantitative fifth-power error bound at every positive order. -/
theorem upperCompensated_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < (upperCompensated n : ℝ) - oddZeta 1 ∧
      (upperCompensated n : ℝ) - oddZeta 1 < 6 / (n : ℝ) ^ 5 := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hp4 : 0 < (n : ℝ) ^ 4 := pow_pos hnR 4
  have hp5 : 0 < (n : ℝ) ^ 5 := pow_pos hnR 5
  have h := Zeta3ErrorEnvelopeEdge.scaledError_deficit_bounds n hn
  have hs :
      0 < (n : ℝ) ^ 4 * ((upperCompensated n : ℝ) - oddZeta 1) ∧
        (n : ℝ) ^ 4 * ((upperCompensated n : ℝ) - oddZeta 1) <
          6 / (n : ℝ) := by
    simpa only [upperCompensated_scaled_identity n hn] using h
  constructor
  · nlinarith only [hp4, hs.1]
  · apply (lt_div_iff₀ hp5).2
    have hm := (lt_div_iff₀ hnR).mp hs.2
    nlinarith only [hm]

/-- Rational addition only introduces the least common multiple of
the actual old denominator and the explicit fourth-power denominator. -/
theorem upperCompensated_den_dvd (n : ℕ) (hn : 1 ≤ n) :
    (upperCompensated n).den ∣
      Nat.lcm (determinantRoot 3 n).den (n ^ 4) := by
  have hn0 : 0 < n := by omega
  have hpow : 0 < n ^ 4 := pow_pos hn0 4
  have hInv : (1 / (n : ℚ) ^ 4).den = n ^ 4 := by
    simpa only [Nat.cast_pow, one_div] using
      Rat.inv_natCast_den_of_pos hpow
  change (determinantRoot 3 n + 1 / (n : ℚ) ^ 4).den ∣
    Nat.lcm (determinantRoot 3 n).den (n ^ 4)
  have h := Rat.add_den_dvd_lcm (determinantRoot 3 n) (1 / (n : ℚ) ^ 4)
  rw [hInv] at h
  exact h

/-- Combined actual-root conclusion joining the admitted analytic edge
to the existing exact rational-denominator edge. -/
theorem upperCompensated_spec (n : ℕ) (hn : 1 ≤ n) :
    0 < (upperCompensated n : ℝ) - oddZeta 1 ∧
      (upperCompensated n : ℝ) - oddZeta 1 < 6 / (n : ℝ) ^ 5 ∧
        (upperCompensated n).den ∣
          Nat.lcm (determinantRoot 3 n).den (n ^ 4) :=
  ⟨(upperCompensated_error_bounds n hn).1,
    (upperCompensated_error_bounds n hn).2,
    upperCompensated_den_dvd n hn⟩

end AttackOnZeta.Zeta3CompensationBridge
