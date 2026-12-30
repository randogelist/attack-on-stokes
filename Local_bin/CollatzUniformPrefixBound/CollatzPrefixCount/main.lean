import CollatzPrefixCount.Spine.Global
import CollatzPrefixCount.Spine.Tail
import CollatzPrefixCount.Spine.Dyadic

/-!
Static candidate for the exponent-20 endpoint. No worker result is claimed.
The only open input to main is Periods.DyadicHistogram 5002.
-/
set_option autoImplicit false

namespace CollatzPrefixCount
open ConditionalClosure ConditionalClosure.Reciprocal20

/-- The short-prefix estimate has no mixing hypothesis. -/
theorem short_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ShortTail A := short_tail_exists

/-- The weaker endpoint excess assumption is also sufficient on its own. -/
theorem prefix_of_excess (mix : IntegerMix 5002) :
    ∃ C : ℝ, 0 ≤ C ∧ PrefixTailBound C (5001 / 100000) := by
  obtain ⟨A,hA,hshort⟩ := short_bound
  obtain ⟨D,hD,hmix⟩ := integer_to_mix mix
  exact prefix_from_mix hD hmix hA hshort

/-- BX34 count estimate from one finite histogram per dyadic length. -/
theorem prefix_bound (mix : Periods.DyadicHistogram 5002) :
    ∃ C : ℝ, 0 ≤ C ∧ PrefixTailBound C (5001 / 100000) :=
  prefix_of_excess (Periods.integer_of_histogram mix)

theorem tao_input (mix : Periods.DyadicHistogram 5002) :
    Nonempty TaoTailInput := by
  obtain ⟨C,hC,h⟩ := prefix_bound mix
  exact (of_bx34_count hC h).2

theorem main (mix : Periods.DyadicHistogram 5002) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 := by
  obtain ⟨C,hC,h⟩ := prefix_bound mix
  exact (of_bx34_count hC h).1

end CollatzPrefixCount
