import OddZetaConditional.Zeta3ErrorEnvelopeEdge
import OddZetaConditional.Zeta3RichardsonEdge

/-!
# Actual-root Richardson bridge after the independent edge checks

The actual normalized error envelope and the independent cancellation
identity now combine to give rational approximants built from the
unchanged determinant roots at n and 2*n. An explicit rational correction
gives a strictly positive error smaller than 3/(5*n^5).

The two prerequisite edges have separate native work-check evidence.
This new bridge supplies no denominator-growth theorem and assumes no
arithmetic cofinality or irrationality result.

PREPARED_SOURCE: native acceptance of this new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3RichardsonBridge

/-- The rational Richardson combination of two actual determinant roots. -/
def richardson (n : ℕ) : ℚ :=
  (16 * determinantRoot 3 (2 * n) - determinantRoot 3 n) / 15

/-- A fixed rational correction makes the approximation strictly lower. -/
def lowerRichardson (n : ℕ) : ℚ :=
  richardson n - 1 / (5 * (n : ℚ) ^ 5)

theorem richardson_cast (n : ℕ) :
    (richardson n : ℝ) = Zeta3RichardsonEdge.richardson
      (determinantRoot 3 n : ℝ) (determinantRoot 3 (2 * n) : ℝ) := by
  unfold richardson Zeta3RichardsonEdge.richardson
  push_cast <;> rfl

theorem lowerRichardson_cast (n : ℕ) :
    (lowerRichardson n : ℝ) = Zeta3RichardsonEdge.lowerRichardson
      (n : ℝ) (determinantRoot 3 n : ℝ)
      (determinantRoot 3 (2 * n) : ℝ) := by
  unfold lowerRichardson richardson Zeta3RichardsonEdge.lowerRichardson
    Zeta3RichardsonEdge.richardson
  push_cast <;> rfl

private theorem actual_deficit_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - (n : ℝ) ^ 4 * (oddZeta 1 - (determinantRoot 3 n : ℝ)) ∧
      1 - (n : ℝ) ^ 4 * (oddZeta 1 - (determinantRoot 3 n : ℝ)) <
        6 / (n : ℝ) := by
  simpa only [Zeta3ErrorEnvelopeEdge.scaledError] using
    Zeta3ErrorEnvelopeEdge.scaledError_deficit_bounds n hn

private theorem doubled_deficit_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < 1 - (2 * (n : ℝ)) ^ 4 *
        (oddZeta 1 - (determinantRoot 3 (2 * n) : ℝ)) ∧
      1 - (2 * (n : ℝ)) ^ 4 *
        (oddZeta 1 - (determinantRoot 3 (2 * n) : ℝ)) <
        6 / (2 * (n : ℝ)) := by
  have hn2 : 1 ≤ 2 * n := by omega
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  simpa only [hcast] using actual_deficit_bounds (2 * n) hn2

/-- The uncorrected rational combination has a strict quintic interval.
Its error need not have either fixed sign. -/
theorem richardson_scaled_bounds (n : ℕ) (hn : 1 ≤ n) :
    -(1 : ℝ) / 5 < (n : ℝ) ^ 5 * (oddZeta 1 - (richardson n : ℝ)) ∧
      (n : ℝ) ^ 5 * (oddZeta 1 - (richardson n : ℝ)) < 2 / 5 := by
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  simpa only [richardson_cast] using
    Zeta3RichardsonEdge.quintic_cancellation_bounds
      (n : ℝ) (oddZeta 1) (determinantRoot 3 n : ℝ)
      (determinantRoot 3 (2 * n) : ℝ) hnR
      (actual_deficit_bounds n hn) (doubled_deficit_bounds n hn)

/-- The corrected rational sequence has a strictly positive scaled error. -/
theorem lowerRichardson_scaled_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < (n : ℝ) ^ 5 * (oddZeta 1 - (lowerRichardson n : ℝ)) ∧
      (n : ℝ) ^ 5 * (oddZeta 1 - (lowerRichardson n : ℝ)) < 3 / 5 := by
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  simpa only [lowerRichardson_cast] using
    Zeta3RichardsonEdge.lowerRichardson_scaled_bounds
      (n : ℝ) (oddZeta 1) (determinantRoot 3 n : ℝ)
      (determinantRoot 3 (2 * n) : ℝ) hnR
      (actual_deficit_bounds n hn) (doubled_deficit_bounds n hn)

/-- The actual zeta value lies strictly above the rational corrected
sequence and less than 3/(5*n^5) above it, at every positive order. -/
theorem lowerRichardson_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < oddZeta 1 - (lowerRichardson n : ℝ) ∧
      oddZeta 1 - (lowerRichardson n : ℝ) <
        (3 / 5 : ℝ) / (n : ℝ) ^ 5 := by
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  simpa only [lowerRichardson_cast] using
    Zeta3RichardsonEdge.lowerRichardson_error_bounds
      (n : ℝ) (oddZeta 1) (determinantRoot 3 n : ℝ)
      (determinantRoot 3 (2 * n) : ℝ) hnR
      (actual_deficit_bounds n hn) (doubled_deficit_bounds n hn)

end AttackOnZeta.Zeta3RichardsonBridge
