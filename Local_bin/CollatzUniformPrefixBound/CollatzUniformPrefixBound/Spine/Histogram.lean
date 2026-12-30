import CollatzUniformPrefixBound.Spine.BXM
import CollatzUniformPrefixBound.Spine.Parity

namespace CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Each order has its own constant, uniform in the dyadic length. -/
theorem dyadic_histogram_at (m : ℕ) : Periods.DyadicHistogram m :=
  histogram_of_joint (m := m) (bxm m)

/-- The order used in the uniform prefix estimate. -/
theorem dyadic_histogram : Periods.DyadicHistogram 5002 :=
  dyadic_histogram_at 5002

#print axioms CollatzUniformPrefixBound.dyadic_histogram

end CollatzUniformPrefixBound
