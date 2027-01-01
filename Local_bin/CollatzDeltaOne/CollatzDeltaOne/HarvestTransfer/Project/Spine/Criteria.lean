import CollatzDeltaOne.HarvestTransfer.Project.Spine.Density
import CollatzDeltaOne.PrimeTransfer.Progressions.Agreement

/-!
The component argument of the pinned project supplies the implication
from density one to termination of every positive start. The numerical
lower bound alone does not give this implication. For the frozen lane,
ProgressionDensityOne means upper density one in the index variable.
-/
namespace CollatzDeltaOne.HarvestTransfer.Project
open Filter Topology
open CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- No positive offset is needed for the lower-density assertion. -/
theorem lane_lower (m b : ℕ) (hm : 0 < m) :
    DensityCounts.PositiveLower (fun i => reachesOne (m*i+b)) := by
  refine DensityCounts.positiveLower_mono (Progressions.successes m b hm) ?_
  intro i hi
  exact (reachesOne_iff_ordinary _).mpr
    ((CollatzDensity.terminates_iff_ordinary _).mp hi)

theorem one_iff_ordinary {δ : ℝ} (hd : HasDensity δ) :
    δ = 1 ↔ CollatzDensity.OrdinaryCollatz := by
  unfold HasDensity at hd
  constructor
  · intro h
    subst δ
    apply Component.ordinary_iff.mp
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    change (count n : ℝ) / n =
      (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / n
    rw [count_eq_prefix n]
  · intro h
    exact tendsto_nhds_unique hd (hasDensity_of_share (Component.ordinary_iff.mpr h))

/-- The project fixes the shortcut progression 768i + 763. -/
theorem one_iff_frozen {δ : ℝ} (hd : HasDensity δ) :
    δ = 1 ↔ CollatzDensity.ProgressionDensityOne := by
  have hf : CollatzDensity.ProgressionDensityOne ↔ CollatzDensity.OrdinaryCollatz :=
    Progressions.upper_iff 768 763 (by decide) (by decide)
  exact (one_iff_ordinary hd).trans hf.symm

/-- The pair certificate tests all requested precisions on the same lane. -/
theorem one_iff_pairs {δ : ℝ} (hd : HasDensity δ) (m b : ℕ)
    (hm : 0 < m) (hb : 0 < b) :
    δ = 1 ↔ Progressions.Pairs m b :=
  (one_iff_ordinary hd).trans (Progressions.pairs_iff m b hm hb).symm

end CollatzDeltaOne.HarvestTransfer.Project
