import CollatzDeltaOne.GoodPaths.main
import CollatzDeltaOne.GoodPaths.PrefixDyadic

/-!
The unrestricted prefix limit and an ordinary finite-time witness for
each cutoff. The constant B is common to all cutoffs. The horizon T
can depend on X. No fixed numerical value of B is asserted.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The project count excludes its upper endpoint. -/
theorem prefix_positive :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) :=
  CollatzDeltaOne.GoodPaths.main

/-- A single positive integer controls every nonempty prefix.
Each hit is counted once, even when it recurs by time T. -/
theorem finite_prefix :
    ∃ B : ℕ, 0 < B ∧ ∀ X : ℕ, 0 < X → ∃ T : ℕ,
      X ≤ B * (witnessed X T).card :=
  positive_iff_all.mp prefix_positive

/-- Inspect one cutoff per block. The same T works throughout that block. -/
theorem finite_blocks :
    ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, ∃ T : ℕ, k < (witnessed (B*k+1) T).card :=
  positive_iff_blocks.mp prefix_positive

/-- A single shift suffices for every binary scale. -/
theorem finite_dyadic :
    ∃ d : ℕ, ∀ n : ℕ, ∃ T : ℕ, 2^n ≤ (witnessed (2^(d+n)) T).card :=
  positive_iff_dyadic.mp prefix_positive

#print axioms CollatzDeltaOne.GoodPaths.main
#print axioms CollatzDeltaOne.GoodPaths.finite_dyadic
#print axioms CollatzDeltaOne.GoodPaths.finite_blocks
#print axioms CollatzDeltaOne.GoodPaths.prefix_positive
#print axioms CollatzDeltaOne.GoodPaths.finite_prefix

end
end CollatzDeltaOne.GoodPaths
