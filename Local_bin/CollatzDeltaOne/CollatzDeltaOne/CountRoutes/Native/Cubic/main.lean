import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Bound
import CollatzDeltaOne.CountRoutes.Native.Spine.Progressions

/-! The exact width and each comparison use the same ordinary
density. The centered deadline law does not enter this statement. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open Filter Topology
open CollatzDeltaOne.Positive.Windows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 ∧
      NarrowBound.bound < bound ∧ Double.bound < bound ∧
      bound < exactBound ∧ exactBound ≤ δ ∧
      (1:ℝ) / 2^(steps+3) < δ ∧
      (∀ a b : ℕ, 0 < a → DensityCounts.PositiveLower (fun i => reachesOne (a*i+b))) ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto monksProduct atTop (𝓝 (δ^2 * (1-δ))) ∧
      (Tendsto monksProduct atTop (𝓝 0) ↔ δ = 1) ∧
      (δ = 1 ↔ CollatzDensity.OrdinaryCollatz) ∧
      (δ = 1 ↔ CollatzDensity.ProgressionDensityOne) ∧
      (∀ a b : ℕ, 0 < a → 0 < b →
        (δ = 1 ↔ CollatzDeltaOne.PrimeTransfer.Progressions.Pairs a b)) := by
  obtain ⟨δ, _, hu, hd⟩ := Project.density_exists
  have hl := lower hd
  have hb := strict_exact.trans_le hl
  have hp : 0 < δ := lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0:ℝ)<2) _)) hb
  exact ⟨δ, hd, hp, hu, gain, gain_r6, sharpen, hl, hb, lane_lower,
    monks_rate hd, monks_limit_of_density hd, monks_zero_of_density_iff hd hp,
    one_iff_ordinary hd, one_iff_frozen hd, one_iff_pairs hd⟩

end CollatzDeltaOne.CountRoutes.Native.Cubic
