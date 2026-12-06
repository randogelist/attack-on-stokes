import OddZetaConditional.Zeta3BetaAdmission

/-!
# First asymptotic edge: an actual-root normalized error envelope

The proved all-order enclosure gives an explicit rational squeeze for
n^4 * (zeta(3) - r_n), where r_n is the unchanged determinant root.
A positive polynomial remainder then gives the global rate

  0 < 1 - n^4 * (zeta(3) - r_n) < 6 / n     (n >= 1).

This edge uses no finite numerical certificate and no arithmetic
cofinality input. It deliberately contains no limit theorem or connecting
bridge: those are separate stages of the asymptotic spine.

PREPARED_SOURCE: native acceptance of these new proof bodies is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ErrorEnvelopeEdge

/-- The fourth-power normalized error of the actual determinant root. -/
def scaledError (n : ℕ) : ℝ :=
  (n : ℝ) ^ 4 * (oddZeta 1 - (determinantRoot 3 n : ℝ))

/-- The exact rational squeeze obtained from the proved actual-root
enclosure, with the upper expression reduced by n^2. -/
theorem scaledError_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 4 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) <
        scaledError n ∧
      scaledError n < (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hp : 0 < (n : ℝ) ^ 4 := pow_pos hnR 4
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have h := Zeta3BetaAdmission.zeta3_error_bounds n hn
  constructor
  · simpa only [scaledError, div_eq_mul_inv, one_mul] using
      mul_lt_mul_of_pos_left h.1 hp
  · calc
      scaledError n < (n : ℝ) ^ 4 *
          (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) :=
        mul_lt_mul_of_pos_left h.2 hp
      _ = (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
        field_simp [hnR.ne', hn1.ne'] <;> ring

/-- A positive remainder proves the lower envelope exceeds 1 - 6/x.
The identity is valid for every positive real x, independently of zeta. -/
private theorem lower_shape_above_linear (x : ℝ) (hx : 0 < x) :
    1 - 6 / x < x ^ 4 / ((x + 1) ^ 2 * (x + 2) ^ 2) := by
  have hx1 : 0 < x + 1 := by positivity
  have hx2 : 0 < x + 2 := by positivity
  have hidentity :
      x ^ 4 / ((x + 1) ^ 2 * (x + 2) ^ 2) - (1 - 6 / x) =
        (23 * x ^ 3 + 66 * x ^ 2 + 68 * x + 24) /
          (x * ((x + 1) ^ 2 * (x + 2) ^ 2)) := by
    field_simp [hx.ne', hx1.ne', hx2.ne'] <;> ring
  have hpositive :
      0 < (23 * x ^ 3 + 66 * x ^ 2 + 68 * x + 24) /
        (x * ((x + 1) ^ 2 * (x + 2) ^ 2)) := by
    positivity
  rw [← hidentity] at hpositive
  linarith only [hpositive]

/-- A global quantitative envelope for the normalized actual-root
error. This is the first edge, without any conclusion about limits. -/
theorem scaledError_deficit_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - scaledError n ∧
      1 - scaledError n < 6 / (n : ℝ) := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h := scaledError_bounds n hn
  have hn1 : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hupper : (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 < 1 := by
    apply (div_lt_iff₀ hn1).2
    nlinarith only [hnR]
  have hlower := lower_shape_above_linear (n : ℝ) hnR
  constructor
  · linarith only [h.2, hupper]
  · linarith only [hlower, h.1]

end AttackOnZeta.Zeta3ErrorEnvelopeEdge
