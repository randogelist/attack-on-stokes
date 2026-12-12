import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxRound

/-!
# Multiplying complex enclosures

Before division by the scale, the error is the sum of two linear
terms and the product of the two input errors. The three extra radius
units cover rounding the center and rounding the radius.
-/

noncomputable section
namespace BKQ

private theorem boxMul_raw (u v : DBox) (z w : ℂ)
    (hu : ‖z - u.val‖ ≤ (u.r : ℝ)) (hv : ‖w - v.val‖ ≤ (v.r : ℝ)) :
    ‖z * w - u.val * v.val‖ ≤
      ((u.size * v.r + v.size * u.r + u.r * v.r : ℤ) : ℝ) := by
  have hsu : 0 ≤ (u.size : ℝ) := (norm_nonneg _).trans u.size_bound
  have hsv : 0 ≤ (v.size : ℝ) := (norm_nonneg _).trans v.size_bound
  have hru : 0 ≤ (u.r : ℝ) := (norm_nonneg _).trans hu
  rw [show z * w - u.val * v.val =
      u.val * (w - v.val) + v.val * (z - u.val) + (z - u.val) * (w - v.val) by ring]
  simp only [Int.cast_add, Int.cast_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul u.size_bound hv (norm_nonneg _) hsu)
      (mul_le_mul v.size_bound hu (norm_nonneg _) hsv)
  · rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) hru

private theorem boxMul_round (u v : DBox) :
    ‖u.val * v.val / (boxScale : ℂ) - (u.mul v).val‖ ≤ 2 := by
  have hv : u.val * v.val = ((u.x * v.x - u.y * v.y : ℤ) : ℂ) +
      ((u.x * v.y + u.y * v.x : ℤ) : ℂ) * Complex.I := by
    simp only [DBox.val, Int.cast_add, Int.cast_sub, Int.cast_mul]
    linear_combination (u.y : ℂ) * (v.y : ℂ) * Complex.I_sq
  rw [hv]
  exact boxRound (u.x * v.x - u.y * v.y) (u.x * v.y + u.y * v.x) boxScale boxScale_pos

theorem DBox.Covers.mul {u v : DBox} {z w : ℂ} (hu : u.Covers z) (hv : v.Covers w) :
    (u.mul v).Covers (z * w) := by
  let t := u.size * v.r + v.size * u.r + u.r * v.r
  have hs : (0 : ℝ) < boxScale := by exact_mod_cast boxScale_pos
  have hn : (boxScale : ℂ) ≠ 0 := by exact_mod_cast boxScale_pos.ne'
  have he : ‖(boxScale : ℂ) * (z * w) - u.val * v.val / (boxScale : ℂ)‖ ≤
      (t : ℝ) / (boxScale : ℝ) := by
    have hid : (boxScale : ℂ) * (z * w) - u.val * v.val / (boxScale : ℂ) =
        (((boxScale : ℂ) * z) * ((boxScale : ℂ) * w) - u.val * v.val) / (boxScale : ℂ) := by
      apply (eq_div_iff hn).mpr
      rw [sub_mul, div_mul_cancel₀ _ hn]
      ring
    rw [hid, norm_div, Complex.norm_int_of_nonneg boxScale_pos.le]
    exact div_le_div_of_nonneg_right
      (boxMul_raw u v ((boxScale : ℂ) * z) ((boxScale : ℂ) * w) hu hv) hs.le
  have hr := he.trans (boxDiv_bound t boxScale boxScale_pos)
  have ht := dist_triangle ((boxScale : ℂ) * (z * w))
    (u.val * v.val / (boxScale : ℂ)) (u.mul v).val
  simp only [dist_eq_norm] at ht
  unfold DBox.Covers
  refine ht.trans ((add_le_add hr (boxMul_round u v)).trans ?_)
  change ((t / boxScale : ℤ) : ℝ) + 1 + 2 ≤ ((t / boxScale + 3 : ℤ) : ℝ)
  rw [Int.cast_add]
  norm_num [add_assoc]

end BKQ
end
