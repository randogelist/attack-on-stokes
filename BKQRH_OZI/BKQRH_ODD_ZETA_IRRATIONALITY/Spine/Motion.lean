import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Disk

/-!
Horizontal motion of any two zeros in the same disk. Keeping the exact
contraction factor yields a slightly narrower interval than the relaxed
bounds 20/19 and 20/11. This comparison does not require differentiating
a parametrization of the zero.
-/

noncomputable section
namespace BKQ

private theorem secant_real {w : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ‖w - ((4 / 3 * a : ℝ) : ℂ)‖ ≤ (13 / 50 : ℝ) * ‖w‖) :
    200 / 189 * a ≤ w.re ∧ w.re ≤ 200 / 111 * a := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hs
  have hprod : (189 * w.re - 200 * a) * (111 * w.re - 200 * a) ≤ 0 := by
    nlinarith only [hs, sq_nonneg w.im]
  constructor
  · by_contra! hlt
    exact (not_lt.mpr hprod) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · by_contra! hgt
    exact (not_lt.mpr hprod) (mul_pos (by linarith) (by linarith))

private theorem quotient_at_zero (h : DiskBounds) {u : ℝ} {s : ℂ}
    (hs : InDisk s) (hz : blend u s = 0) : diskH s = (u : ℂ) := by
  exact (div_eq_iff (h.den_ne s hs)).mpr (by
    unfold diskDen
    unfold blend at hz
    linear_combination hz)

/-- Horizontal displacement per unit change in the real mixture parameter. -/
theorem disk_secant (h : DiskBounds) {u v : ℝ} (huv : u ≤ v)
    {s t : ℂ} (hs : InDisk s) (ht : InDisk t)
    (hz : blend u s = 0) (hw : blend v t = 0) :
    200 / 189 * (v - u) ≤ t.re - s.re ∧ t.re - s.re ≤ 200 / 111 * (v - u) := by
  have he : diskResidual t - diskResidual s =
      (t - s) - ((4 / 3 * (v - u) : ℝ) : ℂ) := by
    unfold diskResidual
    rw [quotient_at_zero h ht hw, quotient_at_zero h hs hz]
    push_cast
    ring
  have hd := h.variation t s ht hs
  rw [he] at hd
  simpa only [Complex.sub_re] using secant_real (sub_nonneg.mpr huv) hd

/-- Compare an existing mixture zero to the anchor at the ordinary zeta zero. -/
theorem disk_offset (h : DiskBounds) {u : ℝ} (hu : 0 ≤ u)
    {s : ℂ} (hs : InDisk s) (hz : blend u s = 0) :
    200 / 189 * u ≤ s.re - 1 / 2 ∧ s.re - 1 / 2 ≤ 200 / 111 * u := by
  obtain ⟨t, ⟨ht, ht0⟩, _⟩ := disk_witness h 0 le_rfl (by norm_num)
  have he : t.re = 1 / 2 := (disk_zero_iff h ht ht0).mpr rfl
  simpa only [sub_zero, he] using disk_secant h hu ht hs ht0 hz

end BKQ
end
