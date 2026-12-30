import CollatzReciprocal20.FixedNaturalDensity.Spine.Transfer

namespace CollatzRS20.FixedNaturalDensity
open Filter Topology
set_option autoImplicit false

theorem main : HistogramBound ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  have hh := histogram_of_bxm28 (bxm28_all 100011)
  exact ⟨hh, hh.limit⟩

#print axioms HistogramBound.cubic
#print axioms HistogramBound.shell
#print axioms HistogramBound.limit
#print axioms main

end CollatzRS20.FixedNaturalDensity
