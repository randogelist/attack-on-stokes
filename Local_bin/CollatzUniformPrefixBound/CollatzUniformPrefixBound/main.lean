import CollatzUniformPrefixBound
import CollatzUniformMinimumTail
import CollatzUniformPrefixBound.Spine.Histogram
import CollatzPrefixCount

/-! The prefix estimate depends only on the finite histogram and the
short-prefix estimates. No assumption on termination or density is used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace CollatzUniformPrefixBound
open ConditionalClosure ConditionalClosure.Reciprocal20

/-- Frozen target, with no additional parameter. -/
theorem main : ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_PREFIX_BOUND :=
  CollatzPrefixCount.prefix_bound dyadic_histogram

theorem uniform_minimum_tail : ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_MINIMUM_TAIL :=
  main

theorem uniform_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y X : ℕ, 1 ≤ Y →
      (prefixCount (OrbitTail Y) X : ℝ) ≤
        C * (Y : ℝ)^(-(5001 / 100000 : ℝ)) * (X : ℝ) :=
  main

theorem consequences :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 ∧ Nonempty TaoTailInput := by
  obtain ⟨C,hC,h⟩ := main
  exact of_bx34_count hC h

theorem reciprocal_summability_20 :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  consequences.1

#print axioms CollatzUniformPrefixBound.main
#print axioms CollatzUniformPrefixBound.uniform_minimum_tail
#print axioms CollatzUniformPrefixBound.consequences

end CollatzUniformPrefixBound
