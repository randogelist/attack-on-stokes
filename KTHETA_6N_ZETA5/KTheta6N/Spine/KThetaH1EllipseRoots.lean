import KTheta6N.Spine.KThetaH1EllipseModulus

/-!
UNCOMPILED AND UNAUDITED algebraic bridge for the complex arcsine
potential. It does not prove the complex potential integral formula or H1.
-/

namespace KTheta.H1EllipseRoots
noncomputable section

/-- Half the sum of the distances to the two foci −1 and 1. -/
def normalizedFocal (w : ℂ) : ℝ := (‖w-1‖+‖w+1‖)/2

/-- The Joukowski parameter sends the focal-distance coordinate to
(|q|+|q|⁻¹)/2. The only premise is q ≠ 0. -/
theorem focal_of_joukowski (q : ℂ) (hq : q ≠ 0) :
    normalizedFocal ((q+q⁻¹)/2) = (‖q‖+‖q‖⁻¹)/2 := by
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsub : (q+q⁻¹)/2-1 = (q-1)^2/(2*q) := by
    field_simp [hq]
    <;> ring
  have hadd : (q+q⁻¹)/2+1 = (q+1)^2/(2*q) := by
    field_simp [hq]
    <;> ring
  have hn2 : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
  have hns : ‖(q+q⁻¹)/2-1‖ = ‖q-1‖^2/(2*‖q‖) := by
    rw [hsub, norm_div, norm_pow, norm_mul, hn2]
  have hna : ‖(q+q⁻¹)/2+1‖ = ‖q+1‖^2/(2*‖q‖) := by
    rw [hadd, norm_div, norm_pow, norm_mul, hn2]
  have hpar : ‖q-1‖^2 + ‖q+1‖^2 = 2*(‖q‖^2+1) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  unfold normalizedFocal
  rw [hns, hna, ← add_div, hpar]
  field_simp [ne_of_gt hqnorm]
  <;> ring

/-- Consequently the inverse ellipse function is the larger of the two
reciprocal root norms. -/
theorem ellipseF_focal_of_joukowski (q : ℂ) (hq : q ≠ 0) :
    H1EllipseModulus.ellipseF (normalizedFocal ((q+q⁻¹)/2)) =
      max ‖q‖ ‖q‖⁻¹ := by
  rw [focal_of_joukowski q hq]
  exact H1EllipseModulus.ellipseF_focal_of_radius ‖q‖ (norm_pos_iff.mpr hq)

end
end KTheta.H1EllipseRoots
