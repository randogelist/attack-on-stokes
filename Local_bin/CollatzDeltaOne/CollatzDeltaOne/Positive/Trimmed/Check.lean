import CollatzDeltaOne.Positive.Trimmed.Prefix
import CollatzDeltaOne.Positive.Trimmed.Consequences
import CollatzDeltaOne.Positive.Spine.Start

/-! A single native build checks the three endpoints and their shared proof.
The explicit estimate here uses the effective constant. -/
namespace CollatzDeltaOne.Positive.Trimmed
open Filter Topology
set_option autoImplicit false

theorem checked_endpoints :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ∧
    DensityCounts.PositiveLower (CollatzDensity.Predecessor 1) ∧
    (0 < Effective.floorValue ∧
      ∃ δ : ℝ, Effective.floorValue ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ)) :=
  ⟨CollatzDeltaOne.Positive.Trimmed.main, positive_lower, Effective.main⟩

#print axioms high_cut
#print axioms rate
#print axioms CollatzDeltaOne.Positive.Trimmed.main
#print axioms uniform_floor
#print axioms Effective.main
#print axioms Effective.ordinary_witnesses
#print axioms positive_prefix_limit
#print axioms prefix_count
#print axioms checked_endpoints

end CollatzDeltaOne.Positive.Trimmed
