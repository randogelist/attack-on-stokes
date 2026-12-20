import OZDI.Spine.Separation

namespace OZDI

/-- A scaled certificate, without division or positivity assumptions on the error. -/
theorem scaled_certificate (a u e w : ℝ)
    (hw : 0 < w) (herr : |u - a| ≤ e)
    (hgap : w * e < w * |u|) : a ≠ 0 := by
  intro ha
  rw [ha, sub_zero] at herr
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left herr hw.le)) hgap

end OZDI
