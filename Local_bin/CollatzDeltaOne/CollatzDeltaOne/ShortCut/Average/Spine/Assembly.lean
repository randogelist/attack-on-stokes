import CollatzDeltaOne.ShortCut.Average.Spine.Estimates
import CollatzDeltaOne.ShortCut.Average.Spine.SeedBound

/-! Separate the finite seed and site construction from the two
local analytic inequalities. Preserve the previous Estimates API. -/
namespace CollatzDeltaOne.ShortCut.Average
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

structure LocalControl (Y : Finset ℕ) : Prop where
  projection : ∀ j, G Y j (stopRank j) ≤ 2 →
    ∀ i, grid j ≤ i → i ≤ grid (j+1) → |G Y j i - G Y j (grid j)| ≤ projectionCost j
  increment : ∀ j, G Y j (grid (j+1)) - G Y (j+1) (grid (j+1)) ≤ testCost j

def CutCoverage : Prop :=
  ∀ i : Fin (3^firstRank), ∃ y ∈ Inverse.layer cutDepth, y % (3^firstRank) = i.val

theorem early_of_representatives {Y : Finset ℕ} (H : Representatives Y firstRank)
    (j : ℕ) (hj : stopRank j ≤ firstRank) : G Y j (stopRank j) ≤ 1 := by
  have hp : 0 < stopRank j := by
    have := grid_large j
    unfold stopRank
    omega
  exact (H.stopped_bounds cutDepth grid stopRank j (stopRank j) hp hj).2

theorem base_of_representatives {Y : Finset ℕ} (hs : Y ⊆ Inverse.layer cutDepth)
    (H : Representatives Y firstRank) :
    (59:ℝ)/100 ≤ G Y 0 firstRank ∧ G Y 0 firstRank ≤ 1 :=
  H.base_bounds hs seed_count

theorem estimates_of_representatives {Y : Finset ℕ} (hs : Y ⊆ Inverse.layer cutDepth)
    (H : Representatives Y firstRank) (hl : LocalControl Y) :
    Estimates Y :=
  ⟨base_of_representatives hs H, early_of_representatives H, hl.projection, hl.increment⟩

theorem estimates_of_coverage (hc : CutCoverage)
    (hl : ∀ Y : Finset ℕ, Y ⊆ Inverse.layer cutDepth →
      Representatives Y firstRank → LocalControl Y) :
    ∃ Y : Finset ℕ, Estimates Y := by
  obtain ⟨Y,hs,H⟩ :=
    select_representatives (S := Inverse.layer cutDepth) (q := firstRank) hc
  exact ⟨Y,estimates_of_representatives hs H (hl Y hs H)⟩

end
end CollatzDeltaOne.ShortCut.Average
