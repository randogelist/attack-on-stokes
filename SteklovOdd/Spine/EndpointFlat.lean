import Spine.PenultimateCubic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The first cosine trial controls the cubic approach to the full-circle
value, giving zero left derivative at the right endpoint. -/

namespace SteklovOdd

open Filter Set
open scoped Topology

theorem cosineFraction_deficit_cubic {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 - cosineFraction x ≤ Real.pi ^ 2 / 6 * (1 - x) ^ 3 := by
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [cosine_deficit_eq]
  have hr := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.2.le)
  exact (sine_defect_cubic hr).2.trans_eq (by ring)

theorem oddCosRecip_deficit_cubic {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 - oddCosRecip x ≤ Real.pi ^ 2 / 6 * (1 - x) ^ 3 :=
  (sub_le_sub_left (oddCosRecip_sandwich hx).1 1).trans (cosineFraction_deficit_cubic hx)

theorem oddCosRecip_left_secant_tendsto_zero :
    Tendsto (fun x : ℝ => (1 - oddCosRecip x) / (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => Real.pi ^ 2 / 6 * (1 - x) ^ 2) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow 2)
  have hu : Tendsto (fun x : ℝ => Real.pi ^ 2 / 6 * (1 - x) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  have hi : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hi] with x hx
    exact div_nonneg (sub_nonneg.mpr (oddCosRecip_lt_one hx).le) (sub_nonneg.mpr hx.2.le)
  · filter_upwards [hi] with x hx
    apply (div_le_iff₀ (sub_pos.mpr hx.2)).mpr
    exact (oddCosRecip_deficit_cubic hx).trans_eq (by ring)

theorem oddCosRecip_hasDerivWithinAt_one :
    HasDerivWithinAt oddCosRecip 0 (Iic 1) 1 := by
  have he : slope oddCosRecip 1 = fun x => (1 - oddCosRecip x) / (1 - x) := by
    funext x
    rw [slope_comm, slope_def_field, oddCosRecip_one]
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, he]
  exact oddCosRecip_left_secant_tendsto_zero

end SteklovOdd
