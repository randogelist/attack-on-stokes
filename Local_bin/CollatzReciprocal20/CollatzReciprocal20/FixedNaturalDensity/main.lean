import CollatzReciprocal20.FixedNaturalDensity.Spine.Transfer
import CollatzReciprocal20.HistogramBound.main

namespace CollatzRS20.FixedNaturalDensity
open Filter Topology
set_option autoImplicit false

theorem main : HistogramBound ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  have hh := HistogramBound.main
  exact ⟨hh, hh.limit⟩

#print axioms bxm28_all
#print axioms HistogramBound.main
#print axioms HistogramBound.cubic
#print axioms HistogramBound.shell
#print axioms HistogramBound.limit
#print axioms main

end CollatzRS20.FixedNaturalDensity
