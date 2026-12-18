import Mathlib.Data.Complex.Basic

/-!
# A7 — Hausdorff moment determinacy

The general theorem is for finite complex Borel measures on [0,1].
The proof route is polynomial density in C([0,1]) followed by uniqueness
in the Riesz representation theorem. The exact complex-measure API is
to be source-inspected before the theorem module is written.
-/

namespace Secondgen.Foundations.A7

/-- Moment sequence of a finite complex measure on the unit interval,
after the measure/integral adapter has been selected. -/
abbrev MomentSequence := ℕ → ℂ

/-- A complete moment-vanishing certificate. This is data for the
measure uniqueness theorem, not itself a measure or a proof of
determinacy. -/
structure VanishingMomentData where
  moments : MomentSequence
  vanish : ∀ n, moments n = 0

end Secondgen.Foundations.A7
