import CollatzDeltaOne.HarvestTransfer.Spine.Ordinary

/-! The minimum is over finite deadlines at each individual cutoff. -/
namespace CollatzDeltaOne.HarvestTransfer.Project
noncomputable section
open Filter Topology
set_option autoImplicit false

def ordinaryProduct (n : ℕ) : ℝ :=
  (count n : ℝ)^2 * minMisses n / (n : ℝ)^3

theorem product_zero {δ : ℝ} (hd : HasDensity δ) (hp : 0 < δ) :
    Tendsto ordinaryProduct atTop (𝓝 0) ↔ δ = 1 := by
  have ht : Tendsto ordinaryProduct atTop (𝓝 (defect δ)) := ordinary_limit_of_density hd
  constructor
  · intro h
    have hz : δ^2 * (1-δ) = 0 := tendsto_nhds_unique ht h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne'))).symm
  · intro h
    simpa only [defect, h, sub_self, mul_zero] using ht

end
end CollatzDeltaOne.HarvestTransfer.Project
