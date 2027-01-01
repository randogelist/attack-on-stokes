import CollatzDeltaOne.PrimeTransfer.Prices.Route
import CollatzDeltaOne.PrimeTransfer.Prices.Certificate
import CollatzDeltaOne.PrimeTransfer.Prices.Budget

/-!
The finite block certificate proves the grid threshold. The remaining
hypotheses are the source measures and the geometric and analytic
constructions in Route.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

theorem grid_threshold : Columns.crossing := by
  intro c _ step
  exact Blocks.threshold c step

def certifiedGrid : Grid := Columns.grid grid_threshold

theorem paper_density {Y : Finset ℕ}
    (weights : Weights Y) (route : Route certifiedGrid Y) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) :=
  route.natural_density weights.ridge

#print axioms grid_threshold
#print axioms paper_density

end CollatzDeltaOne.PrimeTransfer.Prices
end
