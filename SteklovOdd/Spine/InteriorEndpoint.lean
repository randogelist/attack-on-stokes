import Spine.GrowingGrid
import Spine.ScaleLimit
import Spine.InteriorConcavity

namespace SteklovOdd

/-- Each interior triple lies in a fixed range on which all sufficiently
large polynomial kernels have ordered contact slopes. -/
theorem oddCosRecip_concave_interior :
    ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip := by
  apply concaveOn_of_slope_anti_adjacent (convex_Ioo 0 1)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  obtain ⟨b, hzb, hb⟩ := exists_between hz.2
  have h := eventually_concaveOn_scaleProfile (b := b) ⟨hz.1.trans hzb, hb⟩
  have tx := tendsto_scaleProfile hx
  have ty := tendsto_scaleProfile hy
  have tz := tendsto_scaleProfile hz
  apply le_of_tendsto_of_tendsto ((tz.sub ty).div_const (z - y)) ((ty.sub tx).div_const (y - x))
  filter_upwards [h] with N hN
  exact hN.slope_anti_adjacent ⟨hx.1, hxy.trans (hyz.trans hzb)⟩ ⟨hz.1, hzb⟩ hxy hyz

theorem oddCosRecip_concave_closed : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip :=
  oddCosRecip_concaveOn_closed oddCosRecip_concave_interior

theorem oddCosRecip_strictMono : StrictMonoOn oddCosRecip (Set.Icc (0 : ℝ) 1) :=
  oddCosRecip_strictMono_of_concave oddCosRecip_concave_interior

theorem uniformGridPass_all (n : ℕ) : UniformGridPass n :=
  uniformGridPass_of_concave oddCosRecip_concave_interior n

theorem gridPass_all (n : ℕ) : GridPass n :=
  (uniformGridPass_all n).gridPass

#print axioms oddCosRecip_concave_interior

end SteklovOdd
