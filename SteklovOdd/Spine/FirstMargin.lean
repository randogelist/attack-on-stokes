import Spine.TwoMode
import Spine.CosineBound
import Spine.HeadTrace

/-! A third harmonic with coefficient one third of the cross term
strictly improves the first cosine trial at every interior fraction. -/

namespace SteklovOdd

noncomputable def firstFraction (t : ℝ) : ℝ :=
  t + Real.sin (Real.pi * t) / Real.pi

noncomputable def firstCoupling (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) / Real.pi

theorem firstCoupling_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < firstCoupling t := by
  have hp := mul_pos Real.pi_pos ht.1
  have hu : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hu
  rw [Real.cos_pi] at hc
  unfold firstCoupling
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp hu)
    (by linarith only [hc])) Real.pi_pos

theorem firstFraction_gain {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    firstFraction t + (firstCoupling t) ^ 2 / 3 ≤ oddCosRecip t := by
  have h₁ : Real.pi * t + Real.sin (Real.pi * t) = firstFraction t * Real.pi := by
    rw [firstFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm t]
  have h₂ : Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) =
      firstCoupling t * Real.pi := by
    rw [firstCoupling, div_mul_cancel₀ _ Real.pi_pos.ne']
  have h₃ : 0 ≤ Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3 := by
    have h := pairMass_nonneg ht 0 1
    rw [pairMass] at h
    linarith only [h]
  have hs := sq_nonneg (firstCoupling t / 3)
  have he : 0 < (1 : ℝ) ^ 2 + 3 * (firstCoupling t / 3) ^ 2 := by
    linarith only [hs]
  have h := twoMode_lower ht 1 (firstCoupling t / 3)
  rw [div_le_iff₀ (mul_pos Real.pi_pos he), pairMass_alt, h₁, h₂] at h
  have hu := mul_le_mul_of_nonneg_right (oddCosRecip_bounds ht).2
    (mul_nonneg Real.pi_pos.le hs)
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith only [h, hu, mul_nonneg h₃ hs]

theorem firstFraction_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    firstFraction t < oddCosRecip t :=
  (lt_add_of_pos_right _ (div_pos (pow_pos (firstCoupling_pos ht) 2)
    (by norm_num : (0 : ℝ) < 3))).trans_le (firstFraction_gain ht)

end SteklovOdd
