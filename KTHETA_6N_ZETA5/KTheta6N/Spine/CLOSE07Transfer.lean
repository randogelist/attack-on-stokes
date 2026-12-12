import KTheta6N.Spine.KThetaH1EllipseDisplacement
import KTheta6N.Spine.CLOSE07Cross

/-! Locally scoped derivative of KThetaH1EllipseClippedTransfer.lean: only dependency and namespace names were adapted. Candidate; no Lean run. -/

/-!
UNCOMPILED AND UNAUDITED candidate transfer. The complex arcsine-potential
ellipse formula is an explicit hypothesis. A source-level candidate for the
clipped-to-vertical integral comparison is supplied below. Neither the
clipped estimate nor H1 is asserted without the ellipse formula.
-/

open MeasureTheory intervalIntegral
namespace KTheta.CLOSE07Transfer
noncomputable section

def complexArcPotential (j : Fin 10) (z : ℂ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ phi in (0:ℝ)..2*Real.pi,
    Real.log ‖z - ((CLOSE07Cross.arcPoint j phi : ℝ) : ℂ)‖

/-- On the real axis this is definitionally the frozen arc potential. -/
theorem complexArcPotential_of_real (j : Fin 10) (c : ℝ) :
    complexArcPotential j (c:ℂ) = H1ActualPotential.arcPotential j c := by
  rfl

/-- The norm of the vertically shifted real displacement is a hypot. -/
theorem vertical_norm (u rho : ℝ) :
    ‖(u:ℂ)+(rho:ℂ)*Complex.I‖ = Real.sqrt (u^2+rho^2) := by
  have hn : 0 ≤ ‖(u:ℂ)+(rho:ℂ)*Complex.I‖ := norm_nonneg _
  have hs : 0 ≤ Real.sqrt (u^2+rho^2) := Real.sqrt_nonneg _
  have hn2 : ‖(u:ℂ)+(rho:ℂ)*Complex.I‖^2 = u^2+rho^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hs2 : (Real.sqrt (u^2+rho^2))^2 = u^2+rho^2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- A positive vertical displacement pointwise dominates the clipped
logarithm; continuity permits integration over the actual arc. -/
theorem clippedMean_le_complex_vertical (j : Fin 10) (c rho : ℝ)
    (hrho : 0 < rho) :
    CLOSE07Cross.clippedMean j c rho ≤
      complexArcPotential j ((c:ℂ)+(rho:ℂ)*Complex.I) := by
  let f : ℝ → ℝ := fun phi =>
    Real.log (max rho |c-CLOSE07Cross.arcPoint j phi|)
  let g : ℝ → ℝ := fun phi =>
    Real.log ‖((c:ℂ)+(rho:ℂ)*Complex.I) -
      ((CLOSE07Cross.arcPoint j phi : ℝ):ℂ)‖
  have hrew (phi : ℝ) :
      ((c:ℂ)+(rho:ℂ)*Complex.I) -
          ((CLOSE07Cross.arcPoint j phi : ℝ):ℂ) =
        ((c-CLOSE07Cross.arcPoint j phi : ℝ):ℂ) +
          (rho:ℂ)*Complex.I := by
    push_cast
    ring
  have hnorm (phi : ℝ) :
      ‖((c:ℂ)+(rho:ℂ)*Complex.I) -
        ((CLOSE07Cross.arcPoint j phi : ℝ):ℂ)‖ =
      Real.sqrt ((c-CLOSE07Cross.arcPoint j phi)^2+rho^2) := by
    rw [hrew phi, vertical_norm]
  have hf : Continuous f := by
    dsimp [f]
    apply Continuous.log (by
      unfold CLOSE07Cross.arcPoint
      fun_prop)
    intro phi
    have hpos : 0 < max rho |c-CLOSE07Cross.arcPoint j phi| :=
      lt_of_lt_of_le hrho (le_max_left _ _)
    exact ne_of_gt hpos
  have hg : Continuous g := by
    dsimp [g]
    apply Continuous.log (by
      unfold CLOSE07Cross.arcPoint
      fun_prop)
    intro phi
    rw [hnorm]
    exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hintf : IntervalIntegrable f volume 0 (2*Real.pi) :=
    hf.intervalIntegrable _ _
  have hintg : IntervalIntegrable g volume 0 (2*Real.pi) :=
    hg.intervalIntegrable _ _
  have hmono : (∫ phi in (0:ℝ)..2*Real.pi, f phi) ≤
      ∫ phi in (0:ℝ)..2*Real.pi, g phi := by
    apply intervalIntegral.integral_mono_on (by positivity) hintf hintg
    intro phi _
    dsimp [f, g]
    rw [hnorm]
    exact H1EllipseDisplacement.log_clipped_le_log_hypot _ _ hrho
  have hpi : (0:ℝ) ≤ (2*Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
  unfold CLOSE07Cross.clippedMean complexArcPotential
  exact mul_le_mul_of_nonneg_left hmono hpi

/-- The complex potential identity implies the sharp clipped estimate
for every n ≥ 10, which is sufficient for eventual H1. -/
theorem clipped_bound_of_ellipse_formula
    (hformula : ∀ (j : Fin 10) (z : ℂ),
      complexArcPotential j z =
        Real.log ((MoEnergyAmend.comparisonRadius j)^2/4) +
          Real.log (H1EllipseModulus.ellipseF
            (H1EllipseDisplacement.focalCoordinate
              (MoEnergyAmend.comparisonRadius j) z)))
    (n : ℕ) (hn : 10 ≤ n) (c : ℝ) (j : Fin 10) :
    CLOSE07Cross.clippedMean j c (H1ActualBlocks.radius n) ≤
      H1ActualPotential.arcPotential j c +
        2 * Real.sqrt (2 * H1ActualBlocks.radius n) /
          MoEnergyAmend.comparisonRadius j := by
  let r := MoEnergyAmend.comparisonRadius j
  let rho := H1ActualBlocks.radius n
  let x := H1EllipseDisplacement.focalCoordinate r (c:ℂ)
  let y := H1EllipseDisplacement.focalCoordinate r ((c:ℂ)+(rho:ℂ)*Complex.I)
  let d := 2*rho/r^2
  have hr : 0 < r := FirstEnergy.comparisonRadius_pos j
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrho : 0 < rho := by
    dsimp [rho, H1ActualBlocks.radius]
    positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdsmall : d ≤ 1/16 := by
    exact H1EllipseDisplacement.actual_increment_small n hn j
  have hx : 1 ≤ x := H1EllipseDisplacement.focalCoordinate_ge_one r hr (c:ℂ)
  have hy : 1 ≤ y := H1EllipseDisplacement.focalCoordinate_ge_one r hr _
  have hdist : y ≤ x+d :=
    H1EllipseDisplacement.focalCoordinate_vertical_le r rho hr (le_of_lt hrho) _
  have hmod := H1EllipseModulus.log_ellipse_modulus_small x y d hx hy hd hdsmall hdist
  have hs : Real.sqrt d = Real.sqrt (2*rho)/r := by
    have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have ht0 : 0 ≤ Real.sqrt (2*rho)/r := by positivity
    have hs2 : (Real.sqrt d)^2 = d := Real.sq_sqrt hd
    have ht2 : (Real.sqrt (2*rho)/r)^2 = d := by
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*rho)]
    nlinarith
  rw [hs] at hmod
  have hcompare := clippedMean_le_complex_vertical j c rho hrho
  rw [hformula j _] at hcompare
  have hbase := complexArcPotential_of_real j c
  rw [hformula j (c:ℂ)] at hbase
  dsimp [x, y] at hmod
  dsimp [r, rho] at *
  have hratio :
      2 * (Real.sqrt (2 * H1ActualBlocks.radius n) / MoEnergyAmend.comparisonRadius j) =
        2 * Real.sqrt (2 * H1ActualBlocks.radius n) / MoEnergyAmend.comparisonRadius j := by
    ring
  rw [hratio] at hmod
  linarith

/-- The eventual sharp bound suffices for the exact frozen H1 arcwise
premise; no result for the finitely many n<10 is required. -/
theorem arcwise_smoothing_of_eventual_sharp_bound
    (hclip : ∀ n : ℕ, 10 ≤ n → ∀ c : ℝ, ∀ j : Fin 10,
      CLOSE07Cross.clippedMean j c (H1ActualBlocks.radius n) ≤
        H1ActualPotential.arcPotential j c +
          2 * Real.sqrt (2 * H1ActualBlocks.radius n) /
            MoEnergyAmend.comparisonRadius j) :
    CLOSE07Arcwise.ArcwiseSmoothing := by
  filter_upwards [Filter.eventually_ge_atTop (10:ℕ)] with n hn
  intro x hx hd i j
  have hnpos : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hK : (0:ℝ) < 8*(n:ℝ) := by positivity
  have hrad : 0 < MoEnergyAmend.comparisonRadius j :=
    FirstEnergy.comparisonRadius_pos j
  have hrho : 0 < H1ActualBlocks.radius n := by
    unfold H1ActualBlocks.radius
    positivity
  have hrhoeq : H1ActualBlocks.radius n = ((8*(n:ℝ))⁻¹)^2 := by
    unfold H1ActualBlocks.radius
    rw [inv_pow]
  have hsqrt : Real.sqrt (H1ActualBlocks.radius n) = (8*(n:ℝ))⁻¹ := by
    rw [hrhoeq, Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hK)]
  have hs2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hroot : 2 * Real.sqrt 2 ≤ (3:ℝ) := by nlinarith
  have herr : 2 * Real.sqrt (2 * H1ActualBlocks.radius n) /
      MoEnergyAmend.comparisonRadius j ≤
        (3 / (8*(n:ℝ))) / MoEnergyAmend.comparisonRadius j := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), hsqrt]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrad)
    have hm := mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr (le_of_lt hK))
    simpa only [div_eq_mul_inv, mul_assoc] using hm
  rw [CLOSE07Cross.actual_pair_eq_clippedMean n x _ hrho i j]
  exact (hclip n hn ((x i)^2) j).trans (by linarith)

/-- The ellipse formula is the only explicit premise of this candidate
route to the actual eventual local smoothing statement. -/
theorem arcwise_smoothing_of_ellipse_formula
    (hformula : ∀ (j : Fin 10) (z : ℂ),
      complexArcPotential j z =
        Real.log ((MoEnergyAmend.comparisonRadius j)^2/4) +
          Real.log (H1EllipseModulus.ellipseF
            (H1EllipseDisplacement.focalCoordinate
              (MoEnergyAmend.comparisonRadius j) z))) :
    CLOSE07Arcwise.ArcwiseSmoothing := by
  apply arcwise_smoothing_of_eventual_sharp_bound
  exact clipped_bound_of_ellipse_formula hformula

end
end KTheta.CLOSE07Transfer
