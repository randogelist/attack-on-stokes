import Spine.PairAnchors
import Spine.InteriorEndpoint
import Spine.ProfileOrder

/-! Interpolate the two trial bounds on the closed interval. Monotonicity
also retains each constant lower bound to the right of its trial point. -/

namespace SteklovOdd

private theorem pair_third_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

private theorem pair_three_fifths_mem : (3 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

theorem pair_small_rate {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : t ≤ 1 / 3) :
    2 * t ≤ oddCosRecip t := by
  have ha : 0 ≤ 1 - 3 * t := by linarith only [hs]
  have hb : 0 ≤ 3 * t := by linarith only [ht.1]
  have h := oddCosRecip_concave_closed.2 ⟨le_rfl, zero_le_one⟩ pair_third_mem ha hb (by ring)
  simp only [smul_eq_mul, oddCosRecip_zero, mul_zero, zero_add] at h
  rw [show 3 * t * (1 / 3) = t by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left pair_anchor_third.1 hb]

theorem pair_middle_rate {t : ℝ} (ha : 1 / 3 ≤ t) (hb : t ≤ 3 / 5) :
    Real.pi * t + 1 ≤ Real.pi * oddCosRecip t ∧
      1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip t := by
  constructor
  · have hl : Real.pi * (1 / 3) + 1 ≤ Real.pi * oddCosRecip (1 / 3) := by
      linarith only [pair_anchor_third.2, Real.pi_pos]
    have hu : 0 ≤ (9 - 15 * t) / 4 := by linarith only [hb]
    have hv : 0 ≤ (15 * t - 5) / 4 := by linarith only [ha]
    have h := oddCosRecip_concave_closed.2 pair_third_mem pair_three_fifths_mem hu hv (by ring)
    simp only [smul_eq_mul] at h
    rw [show (9 - 15 * t) / 4 * (1 / 3) + (15 * t - 5) / 4 * (3 / 5) = t by ring] at h
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hl hu, mul_le_mul_of_nonneg_left pair_anchor_three_fifths.1 hv]
  · have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨pair_third_mem.1.trans ha, hb.trans pair_three_fifths_mem.2⟩
    exact pair_anchor_third.2.trans
      (mul_le_mul_of_nonneg_left (oddCosRecip_monotone pair_third_mem ht ha) Real.pi_pos.le)

theorem pair_large_rate {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : 3 / 5 ≤ t) :
    11 / 12 ≤ oddCosRecip t :=
  pair_anchor_three_fifths.2.trans
    (oddCosRecip_monotone pair_three_fifths_mem ⟨ht.1.le, ht.2.le⟩ hs)

end SteklovOdd
