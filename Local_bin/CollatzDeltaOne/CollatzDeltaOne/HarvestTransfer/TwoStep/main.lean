import CollatzDeltaOne.HarvestTransfer.TwoStep.Spine.Bound
import CollatzDeltaOne.HarvestTransfer.Project.Spine.Product
import CollatzDeltaOne.HarvestTransfer.Project.Spine.Witness

/-!
Numerical and analytical results for the same ordinary density.
The project supplies the weighted estimate, the component result,
and the fixed-progression transfer. No sparse interval input occurs.
-/
namespace CollatzDeltaOne.HarvestTransfer.TwoStep
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open Filter Topology
open CollatzDeltaOne.HarvestTransfer.Project
open CollatzDeltaOne.PrimeTransfer

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 ∧
      Variable.price previous < bound ∧ bound ≤ δ ∧
      1 / (2:ℝ)^(15702725882987063936 * (3:ℕ)^540000000023237900061) < δ ∧
      1 / (2:ℝ)^budget < δ ∧ Quantified δ budget ∧
      (∀ m b : ℕ, 0 < m → DensityCounts.PositiveLower (fun i => reachesOne (m*i+b))) ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto ordinaryProduct atTop (𝓝 (defect δ)) ∧
      (Tendsto ordinaryProduct atTop (𝓝 0) ↔ δ = 1) ∧
      (δ = 1 ↔ CollatzDensity.OrdinaryCollatz) ∧
      (δ = 1 ↔ CollatzDensity.ProgressionDensityOne) ∧
      (∀ m b : ℕ, 0 < m → 0 < b →
        (δ = 1 ↔ Witnesses m b) ∧ (δ = 1 ↔ Progressions.Pairs m b)) := by
  obtain ⟨δ,hd,hu,hl,hb,hc⟩ := CollatzDeltaOne.HarvestTransfer.TwoStep.density
  have hp : 0 < δ := lt_trans (div_pos zero_lt_one
    (pow_pos (by norm_num : (0:ℝ) < 2) _)) hb
  have ho := one_iff_ordinary hd
  refine ⟨δ,hd,hp,hu,gain,hl,hc,hb,quantitative _ hb hu,lane_lower,ap32_limit hd,
    ordinary_limit_of_density hd,product_zero hd hp,ho,one_iff_frozen hd,?_⟩
  intro m b hm hb'
  exact ⟨ho.trans (witness_iff m b hm hb').symm,one_iff_pairs hd m b hm hb'⟩

end CollatzDeltaOne.HarvestTransfer.TwoStep
