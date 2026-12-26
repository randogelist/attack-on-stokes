import Spine.EdgeSqueeze
import Spine.EndpointFlat

/-! The leading cubic coefficient of the profile deficit at the right endpoint. -/

namespace SteklovOdd

open Filter Set
open scoped Topology

theorem oddCosRecip_normalized_cubic_lower {t : ℝ} (ht : t ∈ Ico (3 / 4 : ℝ) 1) :
    (1 - 2 * Real.sqrt (1 - t)) * (Real.pi ^ 2 / 6 - Real.pi ^ 4 / 120 * (1 - t) ^ 2) ≤
      (1 - oddCosRecip t) / (1 - t) ^ 3 := by
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hs : Real.sqrt (1 - t) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [ht.1]
  have hk : 0 ≤ 1 - 2 * Real.sqrt (1 - t) := by linarith only [hs]
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr ht.2) 3), mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ hk).trans (oddCosRecip_deficit_sqrt ht')
  apply le_of_mul_le_mul_right _ Real.pi_pos
  rw [cosine_deficit_eq]
  have hr := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.2.le)
  refine le_trans (le_of_eq ?_) (sine_defect_cubic hr).1
  ring

theorem oddCosRecip_cubic_limit :
    Tendsto (fun t : ℝ => (1 - oddCosRecip t) / (1 - t) ^ 3)
      (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 6)) := by
  let g (t : ℝ) :=
    (1 - 2 * Real.sqrt (1 - t)) * (Real.pi ^ 2 / 6 - Real.pi ^ 4 / 120 * (1 - t) ^ 2)
  have hd : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
  have hs : Continuous (fun t : ℝ => Real.sqrt (1 - t)) := Real.continuous_sqrt.comp hd
  have hc : Continuous g := by
    unfold g
    exact (continuous_const.sub (continuous_const.mul hs)).mul
      (continuous_const.sub (continuous_const.mul (hd.pow 2)))
  have hl : Tendsto g (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 6)) := by
    simpa [g] using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  have hi : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (3 / 4 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hi] with t ht
    exact oddCosRecip_normalized_cubic_lower ⟨ht.1.le, ht.2⟩
  · filter_upwards [hi] with t ht
    apply (div_le_iff₀ (pow_pos (sub_pos.mpr ht.2) 3)).mpr
    exact oddCosRecip_deficit_cubic ⟨by linarith only [ht.1], ht.2⟩

end SteklovOdd
