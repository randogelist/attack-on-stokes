import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!+# Independent algebraic edge: cancellation of a quartic approximation error

The inputs are two real approximants at scales t and 2t. An explicit
O(1/t) bound on their normalized quartic deficits implies a quintic bound
after Richardson cancellation. A rational correction makes the resulting
error strictly positive. No zeta value, determinant, or analytic limit is
used in this edge. The actual-root bridge is a later construction.

PREPARED_SOURCE: native acceptance of these proof bodies is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3RichardsonEdge

def richardson (r s : ℝ) : ℝ := (16 * s - r) / 15

def lowerRichardson (t r s : ℝ) : ℝ :=
  richardson r s - 1 / (5 * t ^ 5)

/-- Cancellation of the entire leading quartic term is an exact identity. -/
theorem quintic_cancellation_identity (t x r s : ℝ) :
    t ^ 5 * (x - richardson r s) =
      (t * (1 - t ^ 4 * (x - r)) -
        t * (1 - (2 * t) ^ 4 * (x - s))) / 15 := by
  unfold richardson
  ring

/-- The two deficit envelopes yield a strict quintic interval. -/
theorem quintic_cancellation_bounds (t x r s : ℝ) (ht : 0 < t)
    (hr : 0 < 1 - t ^ 4 * (x - r) ∧
      1 - t ^ 4 * (x - r) < 6 / t)
    (hs : 0 < 1 - (2 * t) ^ 4 * (x - s) ∧
      1 - (2 * t) ^ 4 * (x - s) < 6 / (2 * t)) :
    -(1 : ℝ) / 5 < t ^ 5 * (x - richardson r s) ∧
      t ^ 5 * (x - richardson r s) < 2 / 5 := by
  have ht2 : 0 < 2 * t := by positivity
  have hr0 := mul_pos ht hr.1
  have hs0 := mul_pos ht hs.1
  have hr6 := (lt_div_iff₀ ht).mp hr.2
  have hs6 := (lt_div_iff₀ ht2).mp hs.2
  rw [quintic_cancellation_identity]
  constructor
  · nlinarith only [hr0, hs6]
  · nlinarith only [hs0, hr6]

/-- A fixed rational correction preserves the new rate and forces a
strict approximation from below. -/
theorem lowerRichardson_scaled_bounds (t x r s : ℝ) (ht : 0 < t)
    (hr : 0 < 1 - t ^ 4 * (x - r) ∧
      1 - t ^ 4 * (x - r) < 6 / t)
    (hs : 0 < 1 - (2 * t) ^ 4 * (x - s) ∧
      1 - (2 * t) ^ 4 * (x - s) < 6 / (2 * t)) :
    0 < t ^ 5 * (x - lowerRichardson t r s) ∧
      t ^ 5 * (x - lowerRichardson t r s) < 3 / 5 := by
  have h := quintic_cancellation_bounds t x r s ht hr hs
  have hid : t ^ 5 * (x - lowerRichardson t r s) =
      t ^ 5 * (x - richardson r s) + 1 / 5 := by
    unfold lowerRichardson
    field_simp [ht.ne'] <;> ring
  rw [hid]
  constructor <;> linarith only [h.1, h.2]

theorem lowerRichardson_error_bounds (t x r s : ℝ) (ht : 0 < t)
    (hr : 0 < 1 - t ^ 4 * (x - r) ∧
      1 - t ^ 4 * (x - r) < 6 / t)
    (hs : 0 < 1 - (2 * t) ^ 4 * (x - s) ∧
      1 - (2 * t) ^ 4 * (x - s) < 6 / (2 * t)) :
    0 < x - lowerRichardson t r s ∧
      x - lowerRichardson t r s < (3 / 5 : ℝ) / t ^ 5 := by
  have h := lowerRichardson_scaled_bounds t x r s ht hr hs
  have ht5 : 0 < t ^ 5 := pow_pos ht 5
  constructor
  · nlinarith only [ht5, h.1]
  · apply (lt_div_iff₀ ht5).2
    simpa only [mul_comm] using h.2

end AttackOnZeta.Zeta3RichardsonEdge
