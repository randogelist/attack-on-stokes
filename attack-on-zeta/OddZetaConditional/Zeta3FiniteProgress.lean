import OddZetaConditional.Zeta3AnnihilatorExistence
import OddZetaConditional.Zeta3FiniteEnclosure
import OddZetaConditional.Zeta3DeterminantCertificate
import OddZetaConditional.Zeta3MomentQuadratic
import OddZetaConditional.Zeta3CauchyComparison

/-!
# Finite progress toward the independent zeta(3) route

This module closes the analytic premise for the actual order-two seed
using the ordinary positive p-series, then strengthens that finite
certificate to factorial five with a refined order-two interval.
It also integrates the exact normalized quadratic minimum and the finite
positive matrix comparisons needed for the all-order error argument.

No general DeterminantEnclosure or cofinal arithmetic input is assumed
in the finite conclusions below. They exclude a finite set of rational
denominators; no irrationality or cofinality conclusion is asserted.

PREPARED_SOURCE: the current integration revision has only static review.
The earlier native attempt built Zeta3CauchyPositivity but failed in the
finite root calculations. No integration pass or certification is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3FiniteProgress

open Zeta3DeterminantCertificate

private theorem root_two_real :
    (determinantRoot 3 2 : ℝ) = (4887 : ℝ) / 4105 := by
  rw [Zeta3ReciprocalCubes.determinantRoot_two]
  norm_num

/-- The old seed's analytic premise is now supplied for this actual
order. This is a local result, not the general all-order enclosure. -/
theorem orderTwo_localEnclosure :
    (determinantRoot 3 2 : ℝ) < oddZeta 1 ∧
      oddZeta 1 ≤ (determinantRoot 3 2 : ℝ) + 1 / 36 := by
  have h := Zeta3FiniteEnclosure.zeta3_root_two_error_bounds
  constructor <;> linarith [h.1, h.2]

/-- The actual order-two certificate excludes factorial-three integers
without an external enclosure argument. -/
theorem orderTwo_factorialThree_not_integer :
    ∀ z : ℤ, ((3 : ℕ).factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  have he := orderTwo_localEnclosure
  rw [root_two_real] at he
  simpa [Nat.factorial] using
    (rawCheck_sound (oddZeta 1) 6 36 4887 4105
      he.1 he.2 rawCheck_six_rootTwo)

/-- A positive correction, justified by the finite enclosure, to the same actual
root. This is an interval endpoint, not a redefinition of determinantRoot. -/
theorem refinedRootTwo_eq :
    determinantRoot 3 2 + 1 / 101 = (497692 / 414605 : ℚ) := by
  rw [Zeta3ReciprocalCubes.determinantRoot_two]
  norm_num

/-- The refined lower endpoint leaves an upper error less than 1/240. -/
theorem refinedRootTwo_bounds :
    (497692 : ℝ) / 414605 < oddZeta 1 ∧
      oddZeta 1 ≤ (497692 : ℝ) / 414605 + 1 / 240 := by
  have h := Zeta3FiniteEnclosure.zeta3_root_two_error_bounds
  rw [root_two_real] at h
  constructor
  · calc
      (497692 : ℝ) / 414605 = (4887 : ℝ) / 4105 + 1 / 101 := by norm_num
      _ < oddZeta 1 := h.1
  · exact (lt_trans h.2 (by norm_num :
      (4887 : ℝ) / 4105 + 1 / 72 <
        (497692 : ℝ) / 414605 + 1 / 240)).le

/-- Literal integer check: the remainder is 19920, and the two sides
are 54533400 and 99505200. This is one finite certificate only. -/
theorem rawCheck_factorialFive_refinedRootTwo :
    rawCheck 120 240 497692 414605 = true := by
  decide

/-- A stronger finite result from the refined order-two interval. -/
theorem orderTwo_factorialFive_not_integer :
    ∀ z : ℤ, ((5 : ℕ).factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  simpa [Nat.factorial] using
    (rawCheck_sound (oddZeta 1) 120 240 497692 414605
      refinedRootTwo_bounds.1 refinedRootTwo_bounds.2
      rawCheck_factorialFive_refinedRootTwo)

/-- The cell is explicit: the factorial-scaled actual zeta value lies
strictly between 144 and 145. -/
theorem zeta3_factorialFive_cell :
    144 < (120 : ℝ) * oddZeta 1 ∧ (120 : ℝ) * oddZeta 1 < 145 := by
  have hl := mul_lt_mul_of_pos_left refinedRootTwo_bounds.1
    (by norm_num : (0 : ℝ) < 120)
  have hu := mul_le_mul_of_nonneg_left refinedRootTwo_bounds.2
    (by norm_num : (0 : ℝ) ≤ 120)
  constructor <;> linarith

/-- An unconditional finite exclusion in the theorem statement: the
only argument is the denominator bound on the candidate rational. -/
theorem ZETA3_FINITE_DENOMINATOR_EXCLUSION
    (q : ℚ) (hq : q.den ≤ 5) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨z, hz⟩ := FactorialSeparation.rational_factorial_integer q 5 hq
  intro he
  apply orderTwo_factorialFive_not_integer z
  rw [he]
  exact hz

/-- The finite certificate also excludes every denominator dividing 120,
including denominators larger than five. -/
theorem ZETA3_FINITE_DIVISOR_EXCLUSION
    (q : ℚ) (hq : q.den ∣ 120) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨d, hd⟩ := hq
  have hdR : (120 : ℝ) = (q.den : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hz : (120 : ℝ) * (q : ℝ) =
      ((q.num * (d : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def, hdR]
    push_cast
    field_simp [hp.ne'] <;> ring
  intro he
  apply orderTwo_factorialFive_not_integer (q.num * (d : ℤ))
  rw [he]
  simpa [Nat.factorial] using hz

theorem zeta3_ne_rat_den_le_six
    (q : ℚ) (hq : q.den ≤ 6) : oddZeta 1 ≠ (q : ℝ) := by
  by_cases h5 : q.den ≤ 5
  · exact ZETA3_FINITE_DENOMINATOR_EXCLUSION q h5
  · have h6 : q.den = 6 := by omega
    apply ZETA3_FINITE_DIVISOR_EXCLUSION q
    rw [h6]
    decide

end AttackOnZeta.Zeta3FiniteProgress
