import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import BKQR_CERTIFICATE.Spine.Strip.Disk
import BKQR_CERTIFICATE.Spine.Strip.Polynomial

/-!
Derive the contraction estimates on the inner disk from two uniform analytic
estimates on the larger disk. All norms in the polynomial estimates are
evaluated in the translated coordinate z = s - center.
-/

noncomputable section
namespace BKQ.Certificate.Strip

/-- The outstanding analytic estimates on the disk of radius 1/4. -/
structure OuterEstimates : Prop where
  den_ne : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → diskDen (center + z) ≠ 0
  approx : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    ‖diskH (center + z) - diskPoly z‖ ≤ 1 / 20000

private def outerError (z : ℂ) : ℂ := diskH (center + z) - diskPoly z

/-- The real parts of both zeta arguments are strictly below the pole. -/
private theorem outerError_diff (h : OuterEstimates) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    DifferentiableAt ℂ outerError z := by
  have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
  have hr : (center + z).re < 1 := by
    rw [Complex.add_re, hc]
    linarith [Complex.re_le_norm z]
  have hn : center + z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hr
    exact lt_irrefl _ hr
  have hn' : center + z - 1 ≠ 1 := by
    intro he
    have hr' := congrArg Complex.re he
    rw [Complex.sub_re, Complex.one_re] at hr'
    linarith
  have hd : DifferentiableAt ℂ (fun w : ℂ => center + w) z := by fun_prop
  have hd' : DifferentiableAt ℂ (fun w : ℂ => center + w - 1) z := by fun_prop
  have hf : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (center + w)) z :=
    (differentiableAt_riemannZeta hn).comp z hd
  have hg : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (center + w - 1)) z :=
    (differentiableAt_riemannZeta hn').comp z hd'
  exact (hf.div (hf.sub hg) (h.den_ne z hz)).sub (diskPoly_diff z)

/-- The Cauchy circle of radius 3/100 fits even at the boundary of the
inner disk. This turns the uniform error 1/20000 into a slope bound 1/600. -/
private theorem outerError_deriv_le (h : OuterEstimates) (z : ℂ) (hz : ‖z‖ ≤ 22 / 100) :
    ‖deriv outerError z‖ ≤ 1 / 600 := by
  have hsub : ∀ w ∈ Metric.closedBall z (3 / 100), ‖w‖ ≤ 1 / 4 := by
    intro w hw
    have hwz : ‖w - z‖ ≤ 3 / 100 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hw
    calc
      ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 / 4 := by linarith
  have hd : DifferentiableOn ℂ outerError (Metric.closedBall z (3 / 100)) :=
    fun w hw => (outerError_diff h w (hsub w hw)).differentiableWithinAt
  have hb : ∀ w ∈ Metric.sphere z (3 / 100), ‖outerError w‖ ≤ 1 / 20000 := by
    intro w hw
    exact h.approx w (hsub w (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hw).le))
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 3 / 100) (hd.diffContOnCl_ball Set.Subset.rfl) hb).trans ?_
  norm_num

private def centeredError (z : ℂ) : ℂ :=
  outerError z + (diskPoly z - 1 / 8 - (3 / 4 : ℂ) * z)

private theorem centeredError_size (h : OuterEstimates) (z : ℂ) (hz : ‖z‖ ≤ 22 / 100) :
    ‖centeredError z‖ ≤ 671 / 20000 := by
  have he : ‖outerError z‖ ≤ 1 / 20000 := h.approx z (by linarith)
  unfold centeredError
  refine (norm_add_le _ _).trans ?_
  linarith [diskPoly_size z hz]

private theorem centeredError_hasDeriv (h : OuterEstimates) (z : ℂ) (hz : ‖z‖ ≤ 22 / 100) :
    HasDerivAt centeredError (deriv outerError z + (deriv diskPoly z - 3 / 4)) z := by
  have he := (outerError_diff h z (by linarith)).hasDerivAt
  have hp := (diskPoly_diff z).hasDerivAt.sub_const (1 / 8 : ℂ)
  have hl : HasDerivAt (fun w : ℂ => (3 / 4 : ℂ) * w) (3 / 4) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (3 / 4 : ℂ)
  exact he.add (hp.sub hl)

/-- Take the mean value bound only after adding the two derivative estimates. -/
private theorem centeredError_variation (h : OuterEstimates) (s t : ℂ)
    (hs : ‖s‖ ≤ 22 / 100) (ht : ‖t‖ ≤ 22 / 100) :
    ‖centeredError s - centeredError t‖ ≤ (39 / 200 : ℝ) * ‖s - t‖ := by
  let K := Metric.closedBall (0 : ℂ) (22 / 100)
  have hm (w : ℂ) : w ∈ K ↔ ‖w‖ ≤ 22 / 100 := by
    simp [K, Metric.mem_closedBall, dist_eq_norm]
  have hconv : Convex ℝ K := convex_closedBall _ _
  refine hconv.norm_image_sub_le_of_norm_deriv_le (f := centeredError)
    (C := 39 / 200) ?_ ?_ ((hm t).mpr ht) ((hm s).mpr hs)
  · intro w hw
    exact (centeredError_hasDeriv h w ((hm w).mp hw)).differentiableAt
  · intro w hw
    have hw' := (hm w).mp hw
    rw [(centeredError_hasDeriv h w hw').deriv]
    refine (norm_add_le _ _).trans ?_
    linarith [outerError_deriv_le h w hw', diskPoly_deriv w hw']

private theorem residual_eq_centered (s : ℂ) :
    diskResidual s = -(4 / 3 : ℂ) * centeredError (s - center) := by
  unfold diskResidual centeredError outerError
  rw [show center + (s - center) = s by ring]
  ring

/-- From the two outer-disk estimates to all three hypotheses of the
contraction argument. Neither a zero nor a derivative bound is assumed. -/
theorem diskBounds_of_outer (h : OuterEstimates) : DiskBounds := by
  have hc : ‖-(4 / 3 : ℂ)‖ = (4 / 3 : ℝ) := by
    rw [norm_neg, norm_div]
    norm_num
  constructor
  · intro s hs
    have hz : ‖s - center‖ ≤ 22 / 100 := hs
    have hd := h.den_ne (s - center) (by linarith)
    rw [show center + (s - center) = s by ring] at hd
    exact hd
  · intro s hs
    rw [residual_eq_centered, norm_mul, hc]
    linarith [centeredError_size h (s - center) hs]
  · intro s t hs ht
    have hv := centeredError_variation h (s - center) (t - center) hs ht
    rw [show s - center - (t - center) = s - t by ring] at hv
    rw [residual_eq_centered s, residual_eq_centered t, ← mul_sub, norm_mul, hc]
    linarith

end BKQ.Certificate.Strip
end
