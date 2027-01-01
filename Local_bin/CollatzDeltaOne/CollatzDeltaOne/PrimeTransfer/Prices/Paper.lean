import CollatzDeltaOne.PrimeTransfer.Prices.Route
import CollatzDeltaOne.PrimeTransfer.Prices.Columns
import CollatzDeltaOne.PrimeTransfer.Prices.Budget

/-!
Numerical specialization of the five-stage argument. The integer
comparison, the source measures, and the geometric and analytic
constructions in Route are explicit hypotheses.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

theorem paper_density {Y : Finset ℕ}
    (crossing : Columns.crossing) (weights : Weights Y)
    (route : Route (Columns.grid crossing) Y) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) :=
  route.natural_density weights.ridge

#print axioms paper_density

end CollatzDeltaOne.PrimeTransfer.Prices
end
