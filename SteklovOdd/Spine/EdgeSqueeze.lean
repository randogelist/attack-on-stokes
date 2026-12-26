import Spine.RelativeBand
import Spine.BandDeficit
import Spine.BandHolder

/-! Balancing relative truncation error and the loss on the omitted arcs.
The leading coefficient of the first cosine deficit is preserved. -/

namespace SteklovOdd

theorem oddCosRecip_deficit_band {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hu : 2 / 3 ≤ t) :
    (1 - 2 * (N : ℝ) * (1 - t) - 1 / (2 * (N : ℝ) + 1)) * (1 - cosineFraction t) ≤
      1 - oddCosRecip t := by
  let d := 1 / (2 * (N : ℝ) + 1)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := add_pos (mul_pos zero_lt_two hn) zero_lt_one
  have hd : 0 < d := one_div_pos.mpr hp
  have hd' : d ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hn])
  have he : (1 - d) * (1 - bandProfile N t) ≤ 1 - oddCosRecip t := by
    have h := oddCosRecip_relative_band hN ht
    rw [show (1 - bandProfile N t) / (2 * (N : ℝ) + 1) = d * (1 - bandProfile N t) by
      unfold d
      ring] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (bandProfile_deficit hN ht hu) (sub_nonneg.mpr hd')
  have hp' := mul_nonneg (mul_nonneg hd.le (mul_nonneg (mul_pos zero_lt_two hn).le
    (sub_nonneg.mpr ht.2.le))) (sub_nonneg.mpr (cosineFraction_bounds ht).2.le)
  change (1 - 2 * (N : ℝ) * (1 - t) - d) * (1 - cosineFraction t) ≤ 1 - oddCosRecip t
  linarith only [h, hp', he]

theorem oddCosRecip_deficit_sqrt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - 2 * Real.sqrt (1 - t)) * (1 - cosineFraction t) ≤ 1 - oddCosRecip t := by
  have hd := sub_nonneg.mpr (cosineFraction_bounds ht).2.le
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
  rcases le_total (2 * Real.sqrt (1 - t)) 1 with h | h
  · have hu : 2 / 3 ≤ t := by
      have hh := pow_le_pow_left₀ (mul_nonneg zero_lt_two.le (Real.sqrt_nonneg (1 - t))) h 2
      linarith only [hh, hs]
    obtain ⟨N, hN, he⟩ := band_cutoff_sqrt (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)) h
    rw [hs] at he
    exact (mul_le_mul_of_nonneg_right (by linarith only [he]) hd).trans
      (oddCosRecip_deficit_band hN ht hu)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd).trans
      (sub_nonneg.mpr (oddCosRecip_bounds ht).2)

end SteklovOdd
