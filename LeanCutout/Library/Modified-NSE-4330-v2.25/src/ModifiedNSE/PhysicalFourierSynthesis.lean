import ModifiedNSE.LatticeMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Spatial reconstruction of real periodic fields in each finite dimension. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalFourierSynthesis
noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

variable {d : ℕ}

/-- Fourier synthesis uses the actual unit torus characters of the coefficient map. -/
def scalar (b : Mode d → ℂ) (x : Periodic.Torus d) : ℂ :=
  ∑' k : Mode d, UnitAddTorus.mFourier k x * b k

def field (c : Coeff d) : Physical.Field d :=
  fun x => WithLp.toLp 2 (fun i => (scalar (fun k => c k i) x).re)

/-- The inverse Fourier series recovers a smooth datum pointwise on the torus. -/
theorem scalar_coeff (a : Physical.Field d) (ha : Periodic.Admissible a)
    (i : Fin d) (x : Periodic.Torus d) :
    scalar (fun k => Physical.coeff a k i) x = ((a x i : ℝ) : ℂ) := by
  let F : C(Periodic.Torus d, ℂ) :=
    ⟨InitialEnergy.component a i, Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
        (InitialEnergy.continuous_of_admissible ha))⟩
  have h : Summable (UnitAddTorus.mFourierCoeff F) := by
    apply Summable.of_norm
    change Summable (fun k : Mode d => ‖Physical.coeff a k i‖)
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      LatticeMoments.physical_moment_summable a ha 0 i
  calc
    _ = ∑' k : Mode d, UnitAddTorus.mFourierCoeff F k * UnitAddTorus.mFourier k x := by
      unfold scalar
      apply tsum_congr
      intro k
      exact mul_comm _ _
    _ = F x := by
      simpa only [smul_eq_mul] using (UnitAddTorus.hasSum_mFourier_series_apply_of_summable h x).tsum_eq

theorem field_coeff (a : Physical.Field d) (ha : Periodic.Admissible a) :
    field (Physical.coeff a) = a := by
  funext x
  ext i
  change (scalar (fun k => Physical.coeff a k i) x).re = a x i
  rw [scalar_coeff a ha i x, Complex.ofReal_re]

private def phaseAxis (j : Fin d) : Periodic.Space d →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

def phase (k : Mode d) : Periodic.Space d →L[ℝ] ℂ :=
  ∑ j : Fin d, (k j : ℂ) • phaseAxis j

def fourierCharacter (k : Mode d) (x : Periodic.Space d) :=
  Complex.exp (phase k x)

theorem character_eq_torus (k : Mode d) (x : Periodic.Space d) :
    fourierCharacter k x = UnitAddTorus.mFourier k (Periodic.quotientPoint x) := by
  change Complex.exp (phase k x) = ∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, phase,
    phaseAxis, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fourierCharacter_norm (k : Mode d) (x : Periodic.Space d) :
    ‖fourierCharacter k x‖ = 1 := by
  rw [character_eq_torus]
  change ‖∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)‖ = 1
  simp only [norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

theorem fourierCharacter_hasFDerivAt (k : Mode d) (x : Periodic.Space d) :
    HasFDerivAt (fourierCharacter k) (fourierCharacter k x • phase k) x :=
  (phase k).hasFDerivAt.cexp

theorem fourierCharacter_contDiff (k : Mode d) : ContDiff ℝ ∞ (fourierCharacter k) :=
  (phase k).contDiff.cexp

def phaseConstant (d : ℕ) := ∑ j : Fin d, ‖phaseAxis j‖

theorem phase_norm_le (k : Mode d) :
    ‖phase k‖ ≤ phaseConstant d * (1 + ∑ j : Fin d, |(k j : ℝ)|) := by
  let L := ∑ j : Fin d, |(k j : ℝ)|
  have hcoord (j : Fin d) : |(k j : ℝ)| ≤ 1 + L := by
    have h : |(k j : ℝ)| ≤ L := Finset.single_le_sum
      (fun l (_ : l ∈ Finset.univ) => abs_nonneg (k l : ℝ)) (Finset.mem_univ j)
    linarith
  calc
    ‖phase k‖ ≤ ∑ j : Fin d, ‖(k j : ℂ) • phaseAxis j‖ := by
      unfold phase
      exact norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (1 + L) * ‖phaseAxis j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; exact mul_comm _ _

/-- Explicit polynomial moment summability for the actual Fourier phase. -/
private def PhaseMoments (b : Mode d → ℂ) : Prop :=
  ∀ m : ℕ, Summable (fun k => ‖b k‖ * ‖phase k‖ ^ m)

private def liftSeries (b : Mode d → ℂ) (x : Periodic.Space d) : ℂ :=
  ∑' k : Mode d, fourierCharacter k x * b k

private theorem PhaseMoments.summable_norm {b : Mode d → ℂ}
    (hb : PhaseMoments b) : Summable (fun k => ‖b k‖) := by
  simpa only [pow_zero, mul_one] using hb 0

private theorem PhaseMoments.summable_first {b : Mode d → ℂ}
    (hb : PhaseMoments b) :
    Summable (fun k => ‖b k‖ * ‖phase k‖) := by
  simpa only [pow_one] using hb 1

private theorem liftSeries_summable {b : Mode d → ℂ}
    (hb : Summable (fun k => ‖b k‖)) (x : Periodic.Space d) :
    Summable (fun k => fourierCharacter k x * b k) := by
  apply Summable.of_norm_bounded hb
  intro k
  simp only [norm_mul, fourierCharacter_norm, one_mul, le_refl]

private theorem liftSeries_continuous {b : Mode d → ℂ}
    (hb : Summable (fun k => ‖b k‖)) : Continuous (liftSeries b) := by
  exact continuous_tsum
    (fun k => (fourierCharacter_contDiff k).continuous.mul continuous_const) hb
    (fun k x => by simp only [norm_mul, fourierCharacter_norm, one_mul, le_refl])

private theorem scalarFourierDerivative_norm (b : Mode d → ℂ)
    (k : Mode d) (x : Periodic.Space d) :
    ‖b k • (fourierCharacter k x • phase k)‖ =
      ‖b k‖ * ‖phase k‖ := by
  simp only [norm_smul, fourierCharacter_norm, one_mul]

private theorem scalarFourierDerivative_summable {b : Mode d → ℂ}
    (hb : Summable (fun k => ‖b k‖ * ‖phase k‖)) (x : Periodic.Space d) :
    Summable (fun k => b k • (fourierCharacter k x • phase k)) := by
  apply Summable.of_norm_bounded hb
  intro k
  exact (scalarFourierDerivative_norm b k x).le

/-- Actual Fréchet derivative of the convergent series. -/
private theorem liftSeries_hasFDerivAt {b : Mode d → ℂ}
    (hzero : Summable (fun k => ‖b k‖))
    (hone : Summable (fun k => ‖b k‖ * ‖phase k‖)) (x : Periodic.Space d) :
    HasFDerivAt (liftSeries b)
      (∑' k : Mode d, b k • (fourierCharacter k x • phase k)) x := by
  exact hasFDerivAt_tsum hone
    (fun k y => (fourierCharacter_hasFDerivAt k y).mul_const (b k))
    (fun k y => (scalarFourierDerivative_norm b k y).le)
    (liftSeries_summable hzero (0 : Periodic.Space d)) x

/-- Every directional derivative is a convergent Fourier multiplier series. -/
private theorem liftSeries_fderiv_apply {b : Mode d → ℂ}
    (hzero : Summable (fun k => ‖b k‖))
    (hone : Summable (fun k => ‖b k‖ * ‖phase k‖)) (x y : Periodic.Space d) :
    fderiv ℝ (liftSeries b) x y =
      liftSeries (fun k => phase k y * b k) x := by
  rw [(liftSeries_hasFDerivAt hzero hone x).fderiv]
  have happ := (ContinuousLinearMap.apply ℝ ℂ y).map_tsum
    (scalarFourierDerivative_summable hone x)
  change (∑' k : Mode d, b k • (fourierCharacter k x • phase k)) y = _
  calc
    _ = ∑' k : Mode d,
        (b k • (fourierCharacter k x • phase k)) y := happ
    _ = _ := by
      apply tsum_congr
      intro k
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring

/-- The concrete weighted decay class is closed under each directional multiplier. -/
private theorem PhaseMoments.directional {b : Mode d → ℂ}
    (hb : PhaseMoments b) (y : Periodic.Space d) :
    PhaseMoments (fun k => phase k y * b k) := by
  intro m
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (fun k => ?_) ((hb (m + 1)).mul_left ‖y‖)
  calc
    _ = ‖phase k y‖ * ‖b k‖ * ‖phase k‖ ^ m := by
      rw [norm_mul]
    _ ≤ (‖phase k‖ * ‖y‖) * ‖b k‖ * ‖phase k‖ ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((phase k).le_opNorm y) (norm_nonneg _))
        (pow_nonneg (norm_nonneg _) _)
    _ = ‖y‖ * (‖b k‖ * ‖phase k‖ ^ (m + 1)) := by
      rw [pow_succ]
      ring

/-- Smoothness at each finite order follows by differentiating the actual sum. -/
private theorem liftSeries_contDiff_nat (n : ℕ) (b : Mode d → ℂ)
    (hb : PhaseMoments b) : ContDiff ℝ n (liftSeries b) := by
  induction n generalizing b with
  | zero => exact contDiff_zero.mpr (liftSeries_continuous (PhaseMoments.summable_norm hb))
  | succ n ih =>
      change ContDiff ℝ ((n : ℕ∞ω) + 1) (liftSeries b)
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨fun x => (liftSeries_hasFDerivAt
        (PhaseMoments.summable_norm hb) (PhaseMoments.summable_first hb) x).differentiableAt, ?_, ?_⟩
      · simp
      · intro y
        have heq : (fun x => fderiv ℝ (liftSeries b) x y) =
            liftSeries (fun k => phase k y * b k) := by
          funext x
          exact liftSeries_fderiv_apply (PhaseMoments.summable_norm hb) (PhaseMoments.summable_first hb) x y
        rw [heq]
        exact ih _ (PhaseMoments.directional hb y)

private theorem liftSeries_contDiff {b : Mode d → ℂ}
    (hb : PhaseMoments b) : ContDiff ℝ ∞ (liftSeries b) :=
  contDiff_infty.mpr (fun n => liftSeries_contDiff_nat n b hb)

private theorem phaseMoments_of_weights (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖)) :
    PhaseMoments b := by
  intro m
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) _
    ((hb m).mul_left (phaseConstant d ^ m))
  intro k
  calc
    _ ≤ ‖b k‖ * (phaseConstant d * (1 + ∑ j : Fin d, |(k j : ℝ)|)) ^ m :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (phase_norm_le k) m) (norm_nonneg _)
    _ = _ := by unfold LatticeMoments.wienerWeight; rw [mul_pow]; ring

private theorem scalar_lift_eq (b : Mode d → ℂ) :
    (fun x : Periodic.Space d => scalar b (Periodic.quotientPoint x)) = liftSeries b := by
  funext x
  unfold scalar liftSeries
  apply tsum_congr
  intro k
  rw [character_eq_torus]

private theorem phase_single (k : Mode d) (j : Fin d) :
    phase k (EuclideanSpace.single j (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ) := by
  simp [phase, phaseAxis, PiLp.single_apply, apply_ite, mul_ite] <;> ring

/-- The first spatial derivative on the lift is the differentiated torus Fourier series. -/
theorem scalar_lift_fderiv_single (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖))
    (x : Periodic.Space d) (j : Fin d) :
    fderiv ℝ (fun z : Periodic.Space d => scalar b (Periodic.quotientPoint z)) x
      (EuclideanSpace.single j (1 : ℝ)) =
      scalar (fun k => ((2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ)) * b k)
        (Periodic.quotientPoint x) := by
  have h := phaseMoments_of_weights b hb
  rw [scalar_lift_eq b, liftSeries_fderiv_apply (PhaseMoments.summable_norm h)
    (PhaseMoments.summable_first h)]
  unfold liftSeries scalar
  apply tsum_congr
  intro k
  change fourierCharacter k x * (phase k (EuclideanSpace.single j (1 : ℝ)) * b k) =
    UnitAddTorus.mFourier k (Periodic.quotientPoint x) *
      (((2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ)) * b k)
  rw [character_eq_torus k x, phase_single k j]

/-- All polynomially weighted absolute moments give a smooth Fourier sum on the Euclidean lift. -/
theorem scalar_contDiff (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖)) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d => scalar b (Periodic.quotientPoint x)) := by
  rw [scalar_lift_eq b]
  exact liftSeries_contDiff (phaseMoments_of_weights b hb)

/-- Synthesis produces a spatially smooth physical velocity in every finite dimension. -/
theorem field_contDiff (c : Coeff d)
    (hc : ∀ (i : Fin d) (m : ℕ), Summable (fun k => LatticeMoments.wienerWeight m k * ‖c k i‖)) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d => field c (Periodic.quotientPoint x)) := by
  apply (contDiff_piLp 2).2
  intro i
  exact Complex.reCLM.contDiff.comp (scalar_contDiff (fun k => c k i) (hc i))

end
end ModifiedNSE.PhysicalFourierSynthesis
