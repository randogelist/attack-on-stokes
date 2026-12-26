import Spine.MissingMass
import Spine.BandProfile
import Spine.CosineBound

/-! A finite band retains almost the entire deficit of its first cosine
when its dimension times the missing arc fraction is small. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem combine_band_deficit {q c H T E B G : ℝ} (hq : 0 < q)
    (hc : 2 / 3 ≤ 1 - (1 - q) * (1 - c)) (hT : 0 ≤ T) (he : H + 3 * T ≤ E)
    (hg : T - G ≤ q * T)
    (hs : q * (1 - q) * (H - c * H) ≤ q * (H + T - B) + (T - G)) :
    B ≤ (1 - (1 - q) * (1 - c)) * E := by
  have hb : B ≤ (1 - (1 - q) * (1 - c)) * H + 2 * T := by
    refine le_of_mul_le_mul_left ?_ hq
    linarith only [hg, hs]
  have hp : 0 ≤ 1 - (1 - q) * (1 - c) := by linarith only [hc]
  linarith only [hb, mul_le_mul_of_nonneg_right hc hT, mul_le_mul_of_nonneg_left he hp]

theorem bandProfile_deficit {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hu : 2 / 3 ≤ t) :
    (1 - 2 * (N : ℝ) * (1 - t)) * (1 - cosineFraction t) ≤ 1 - bandProfile N t := by
  let q := 2 * (N : ℝ) * (1 - t)
  have hq : 0 < q := mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hN)) (sub_pos.mpr ht.2)
  have hc : 2 / 3 ≤ 1 - (1 - q) * (1 - cosineFraction t) := by
    have hu' : Real.pi * t < Real.pi := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
    have hs := div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) hu') Real.pi_pos
    have ht' : t ≤ cosineFraction t := le_add_of_nonneg_right hs.le
    linarith only [hu, ht', mul_nonneg hq.le (sub_nonneg.mpr (cosineFraction_bounds ht).2.le)]
  rw [le_sub_comm]
  have hpos : 0 ≤ 1 - (1 - q) * (1 - cosineFraction t) := by linarith only [hc]
  apply bandProfile_le_of_mass hpos
  intro a ha
  have hs : (a.erase 0).support ⊆ Finset.range N := by
    rw [Finsupp.support_erase]
    exact Finset.Subset.trans (Finset.erase_subset _ _) ha
  have hf := (analyticOnNhd_trigEval (baseMode 1 a)).continuous
  have hh : Continuous (fun x => a 0 * Real.cos x) := continuous_const.mul Real.continuous_cos
  have hg := (analyticOnNhd_trigEval (baseMode 1 (a.erase 0))).continuous
  have hΓ : symArcs t 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have h := missing_mass_square hΓ hf hh hg (cosine_split a) hq.le
  rw [cosine_head_full, cosine_head_mass ht, cosine_full_split] at h
  exact combine_band_deficit hq hc
    (intervalIntegral.integral_nonneg_of_forall Real.two_pi_pos.le (fun _ => sq_nonneg _))
    (cosine_tail_energy a) (band_missing_mass hs ht) h

end SteklovOdd
