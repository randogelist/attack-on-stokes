import Spine.CubicLimit

/-! A uniform cubic lower bound on the endpoint interval of length r². -/

namespace SteklovOdd

theorem oddCosRecip_cubic_rate {t r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (hs : 1 - t ≤ r ^ 2) :
    (1 - 3 * r) * (Real.pi ^ 2 / 6) * (1 - t) ^ 3 ≤ 1 - oddCosRecip t := by
  have hq : r ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hr hu 2).trans_eq (by norm_num)
  have ht' : t ∈ Set.Ico (3 / 4 : ℝ) 1 := ⟨by linarith only [hs, hq], ht.2⟩
  have hroot : Real.sqrt (1 - t) ≤ r := Real.sqrt_le_iff.mpr ⟨hr, hs⟩
  have hrr : r ^ 2 ≤ r := by
    rw [pow_two]
    linarith only [hr, mul_le_mul_of_nonneg_left hu hr]
  have hd : (1 - t) ^ 2 ≤ r :=
    (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (hs.trans hrr) 2).trans hrr
  have hp : Real.pi ^ 2 ≤ 20 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2).trans (by norm_num)
  have he : Real.pi ^ 2 * (1 - t) ^ 2 ≤ 20 * r :=
    mul_le_mul hp hd (sq_nonneg _) (by norm_num)
  have hc : 0 ≤ Real.pi ^ 2 / 6 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [← le_div_iff₀ (pow_pos (sub_pos.mpr ht.2) 3)]
  refine le_trans ?_ (oddCosRecip_normalized_cubic_lower ht')
  calc
    _ ≤ ((1 - 2 * r) * (1 - r)) * (Real.pi ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg r]) hc
    _ = (1 - 2 * r) * ((1 - r) * (Real.pi ^ 2 / 6)) := mul_assoc _ _ _
    _ ≤ (1 - 2 * Real.sqrt (1 - t)) *
        ((1 - Real.pi ^ 2 * (1 - t) ^ 2 / 20) * (Real.pi ^ 2 / 6)) :=
      mul_le_mul (by linarith only [hroot])
        (mul_le_mul_of_nonneg_right (by linarith only [he]) hc)
        (mul_nonneg (by linarith only [hu]) hc) (by linarith only [hroot, hu])
    _ = _ := by ring

end SteklovOdd
