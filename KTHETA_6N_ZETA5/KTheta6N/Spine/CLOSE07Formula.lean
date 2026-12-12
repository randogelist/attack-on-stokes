import KTheta6N.Spine.KThetaH1EllipseRoots
import KTheta6N.Spine.CLOSE07Transfer
import KTheta6N.Spine.KThetaH1MoArcsineAtoms

/-! Locally scoped derivative of KThetaH1ComplexEllipseFormula.lean: only dependency and namespace names were adapted. Candidate; no Lean run. -/

/-!
UNCOMPILED AND UNAUDITED candidate complex arcsine-potential formula.
This connects the generic arcsine integral and the focal-coordinate root
algebra. It must not be treated as a proved H1 input before compilation and
theorem-level axiom audit of this exact source and its dependencies.
-/

open Real MeasureTheory intervalIntegral
namespace KTheta.CLOSE07Formula
noncomputable section

/-- The two reciprocal roots contribute the log of their larger norm. -/
theorem posLog_add_posLog_inv (a : ℝ) (ha : 0 < a) :
    Real.posLog a + Real.posLog a⁻¹ = Real.log (max a a⁻¹) := by
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  have hprod : a*a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha)
  by_cases h : 1 ≤ a
  · have hi : a⁻¹ ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hai.le]
    have hmax : a⁻¹ ≤ a := le_trans hi h
    rw [Real.posLog_apply, Real.posLog_apply, Real.log_inv,
      max_eq_right (Real.log_nonneg h),
      max_eq_left (neg_nonpos.mpr (Real.log_nonneg h)),
      max_eq_left hmax]
    simp
  · have h' : a ≤ 1 := le_of_not_ge h
    have hi : 1 ≤ a⁻¹ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h') hai.le]
    have hmax : a ≤ a⁻¹ := le_trans h' hi
    have hl : Real.log a ≤ 0 := Real.log_nonpos ha.le h'
    rw [Real.posLog_apply, Real.posLog_apply, Real.log_inv,
      max_eq_left hl, max_eq_right (neg_nonneg.mpr hl), max_eq_right hmax,
      Real.log_inv]
    simp

/-- Any pair of roots of q²−2wq+1=0 yields the ellipse term. -/
theorem root_log_sum (w s : ℂ) (hs : s^2 = w^2-1) :
    Real.posLog ‖w+s‖ + Real.posLog ‖w-s‖ =
      Real.log (H1EllipseModulus.ellipseF (H1EllipseRoots.normalizedFocal w)) := by
  have hp : (w-s)*(w+s) = 1 := by linear_combination -hs
  have hq : w+s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hp
    norm_num at hp
  have hi : (w+s)⁻¹ = w-s := by
    calc
      (w+s)⁻¹ = 1*(w+s)⁻¹ := by ring
      _ = ((w-s)*(w+s))*(w+s)⁻¹ := by rw [hp]
      _ = w-s := by rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
  have hw : ((w+s)+(w+s)⁻¹)/2 = w := by rw [hi]; ring
  have hf := H1EllipseRoots.ellipseF_focal_of_joukowski (w+s) hq
  rw [hw] at hf
  have hn : 0 < ‖w+s‖ := norm_pos_iff.mpr hq
  rw [hf, ← norm_inv, hi]
  have hh := posLog_add_posLog_inv ‖w+s‖ hn
  rw [← norm_inv, hi] at hh
  exact hh

/-- Normalize the foci [0,r²] to [−1,1]. -/
theorem normalized_focal_eq (r : ℝ) (hr : 0 < r) (z : ℂ) :
    H1EllipseRoots.normalizedFocal ((z-(r^2/2 : ℝ))/(r^2/2 : ℝ)) =
      H1EllipseDisplacement.focalCoordinate r z := by
  let d : ℝ := r^2/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  have hminus : (z-(d:ℂ))/(d:ℂ)-1 = (z-((r^2:ℝ):ℂ))/(d:ℂ) := by
    have hrr : (((r^2 : ℝ) : ℂ)) = 2 * (d : ℂ) := by
      dsimp [d]
      push_cast <;> ring
    rw [hrr]
    field_simp [hdc] <;> ring
  have hplus : (z-(d:ℂ))/(d:ℂ)+1 = z/(d:ℂ) := by
    field_simp [hdc]
    <;> ring
  change H1EllipseRoots.normalizedFocal ((z-(d:ℂ))/(d:ℂ)) = _
  unfold H1EllipseRoots.normalizedFocal H1EllipseDisplacement.focalCoordinate
  rw [hminus, hplus, norm_div, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  dsimp [d]
  have hrne : r ≠ 0 := ne_of_gt hr
  field_simp [hrne]
  <;> ring

/-- Universal complex potential of each actual frozen comparison arc. -/
theorem complex_arc_potential_ellipse (j : Fin 10) (z : ℂ) :
    CLOSE07Transfer.complexArcPotential j z =
      Real.log ((MoEnergyAmend.comparisonRadius j)^2/4) +
        Real.log (H1EllipseModulus.ellipseF
          (H1EllipseDisplacement.focalCoordinate
            (MoEnergyAmend.comparisonRadius j) z)) := by
  let r := MoEnergyAmend.comparisonRadius j
  let d : ℝ := r^2/2
  let w : ℂ := (z-(d:ℂ))/(d:ℂ)
  let s : ℂ := (w^2-1)^((2:ℕ):ℂ)⁻¹
  have hr : 0 < r := FirstEnergy.comparisonRadius_pos j
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : s^2 = w^2-1 := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hm := H1MoArcsinePort.arc_log_integral (z := z) (m := d) (r := d)
    hd (sq := s) (by simpa only [w] using hs)
  have hf := root_log_sum w s hs
  have hnorm : H1EllipseRoots.normalizedFocal w =
      H1EllipseDisplacement.focalCoordinate r z := by
    simpa only [w, d] using normalized_focal_eq r hr z
  rw [hnorm] at hf
  have harc (θ : ℝ) : H1MoArcsinePort.arcCurve d d θ =
      ((CLOSE07Cross.arcPoint j θ : ℝ):ℂ) := by
    unfold H1MoArcsinePort.arcCurve CLOSE07Cross.arcPoint d r
    congr 1
    ring
  simp_rw [harc] at hm
  have hlog : Real.log (d/2) = Real.log (r^2/4) := by congr 1 <;> dsimp [d] <;> ring
  rw [hlog] at hm
  have hpi : (2*Real.pi:ℝ) ≠ 0 := by positivity
  unfold CLOSE07Transfer.complexArcPotential
  rw [hm]
  rw [add_assoc, hf]
  field_simp [hpi] <;> rfl

/-- The exact H1 arcwise premise, conditional only on imported candidate
proofs successfully compiling and passing their eventual axiom audits. -/
theorem arcwise_smoothing : CLOSE07Arcwise.ArcwiseSmoothing :=
  CLOSE07Transfer.arcwise_smoothing_of_ellipse_formula
    complex_arc_potential_ellipse

end
end KTheta.CLOSE07Formula
