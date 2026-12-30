import FrontierArchive.Imports

/-!
# Conditional ordinary-counting closure

This file contains scalar closure lemmas only. In a counting application, `b`,
`d`, and `a` represent ordinary bad counts, discounted first-entry mass, and
carrier counts, all divided by the same positive block length.

The finite Green estimate is the hypothesis `d j <= 84 * a j`. It does not by
itself prove that ordinary bad density vanishes. The reverse-discount estimate
and the vanishing amplified carrier bound remain explicit theorem hypotheses.
No actual Collatz first-entry estimate is assumed as an axiom or instantiated
in this file.
-/

open Filter
open scoped Topology

namespace CollatzHalfHeight

/-- Finite scalar bookkeeping, conditional on a reverse-discount bound. -/
theorem COUNTING_BOUND_CONDITIONAL
    {N D A K : ℝ}
    (hK : 0 ≤ K)
    (hReverse : N ≤ K * D)
    (hGreen : D ≤ 84 * A) :
    N ≤ 84 * K * A := by
  calc
    N ≤ K * D := hReverse
    _ ≤ K * (84 * A) := mul_le_mul_of_nonneg_left hGreen hK
    _ = 84 * K * A := by ring

/--
Conditional closure for normalized ordinary counts. The missing arithmetic
reverse-discount estimate is `hReverse`; control of the amplified carrier is
`hSource`. The Green bound alone is insufficient for this conclusion.

Only the nonnegativity assumptions needed by the proof are requested.
-/
theorem COUNTING_CLOSURE_CONDITIONAL
    (b d a amplification : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j)
    (hAmplification : ∀ j, 0 ≤ amplification j)
    (hGreen : ∀ j, d j ≤ 84 * a j)
    (hReverse : ∀ j, b j ≤ amplification j * d j)
    (hSource : Tendsto (fun j => amplification j * a j) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  have hBound : ∀ j, b j ≤ (amplification j * a j) * 84 := by
    intro j
    calc
      b j ≤ amplification j * d j := hReverse j
      _ ≤ amplification j * (84 * a j) :=
        mul_le_mul_of_nonneg_left (hGreen j) (hAmplification j)
      _ = (amplification j * a j) * 84 := by ring
  have hLimit :
      Tendsto (fun j => (amplification j * a j) * 84) atTop (𝓝 0) := by
    simpa using hSource.mul_const (84 : ℝ)
  exact squeeze_zero hb hBound hLimit

/--
The strict exponent budget yields a positive decay margin. This is only a
real-number inequality: it does not instantiate a counting or selection bound.
-/
theorem EXPONENT_BUDGET_MARGIN_POSITIVE
    {α θ ξ c η δ : ℝ}
    (hBudget : 2 * α + θ + ξ / 2 + c * η < δ) :
    0 < δ - (2 * α + θ + ξ / 2 + c * η) := by
  exact sub_pos.mpr hBudget

end CollatzHalfHeight
