import CollatzReciprocal20.Spine.Bands
import CollatzReciprocal20.Spine.Transfer
import CollatzReciprocal20.Spine.BXM28

/-!
Histogram reduction. The endpoint statement in Spine.Statement is unchanged.
The histogram estimate is an explicit proof obligation. No instance
of it is assumed globally, and no placeholder supplies it.
-/

namespace CollatzRS20

theorem main (mix : HistogramBound) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  summability_of_residue (residue_of_lifts (lifts_of_histogram mix))

theorem of_bxm28 (h : BXM28 100011) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  main (histogram_of_bxm28 h)

theorem of_fixed_length_mixing (h : FixedLengthMixing) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  main (histogram_of_fixed h)

theorem of_period_mixing (h : PeriodMixing) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  of_fixed_length_mixing (fixed_of_period h)

/-- Without a summability bound there must be arbitrarily large
scales at which the explicit finite histogram test fails. -/
theorem violation_of_failure
    (h : ¬ ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20) :
    ∀ J : ℕ, ∃ j ≥ J, 2 ^ depth j < precision j * discrepancy (depth j) := by
  intro J
  by_contra! hJ
  exact h (main ⟨J,hJ⟩)

end CollatzRS20
