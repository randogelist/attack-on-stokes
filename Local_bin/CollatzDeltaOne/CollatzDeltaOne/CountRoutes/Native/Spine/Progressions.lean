import CollatzDeltaOne.CountRoutes.Spine.CountBridge
import CollatzDeltaOne.CountRoutes.Spine.Monks
import CollatzDeltaOne.PrimeTransfer.Progressions.Agreement

/-! These project statements concern positive lower density and tests
for density one. They do not assume equality of all progression limits. -/
namespace CollatzDeltaOne.CountRoutes.Native
open Filter Topology
open CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem lane_lower (m b : ℕ) (hm : 0 < m) :
    DensityCounts.PositiveLower (fun i => reachesOne (m*i+b)) := by
  refine DensityCounts.positiveLower_mono (Progressions.successes m b hm) ?_
  intro i hi
  exact (Project.reachesOne_iff_ordinary _).mpr
    ((CollatzDensity.terminates_iff_ordinary _).mp hi)

theorem one_iff_ordinary {δ : ℝ} (hd : HasDensity δ) :
    δ = 1 ↔ CollatzDensity.OrdinaryCollatz := by
  have ht := Project.share_iff.mp hd
  refine Iff.trans ?_ Component.ordinary_iff
  constructor
  · intro h
    rwa [h] at ht
  · exact fun h => tendsto_nhds_unique ht h

theorem one_iff_frozen {δ : ℝ} (hd : HasDensity δ) :
    δ = 1 ↔ CollatzDensity.ProgressionDensityOne := by
  have h : CollatzDensity.ProgressionDensityOne ↔ CollatzDensity.OrdinaryCollatz :=
    Progressions.upper_iff 768 763 (by decide) (by decide)
  exact (one_iff_ordinary hd).trans h.symm

theorem one_iff_pairs {δ : ℝ} (hd : HasDensity δ) (m b : ℕ)
    (hm : 0 < m) (hb : 0 < b) :
    δ = 1 ↔ Progressions.Pairs m b :=
  (one_iff_ordinary hd).trans (Progressions.pairs_iff m b hm hb).symm

theorem product_iff_pairs {δ : ℝ} (hd : HasDensity δ) (hp : 0 < δ)
    (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Tendsto monksProduct atTop (𝓝 0) ↔ Progressions.Pairs m b :=
  (monks_zero_of_density_iff hd hp).trans (one_iff_pairs hd m b hm hb)

end CollatzDeltaOne.CountRoutes.Native
