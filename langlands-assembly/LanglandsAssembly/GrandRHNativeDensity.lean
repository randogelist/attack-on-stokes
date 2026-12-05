import LanglandsAssembly.GrandRHNativeCircle

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Topology

namespace LanglandsAssembly
namespace GrandRHNativeDensity

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHFourierClosure GrandRHNativeCircle

/-!
# Construct the circle moment measure without a Fourier exchange premise

Continuity is needed only on the unit circle, where the base measure is
supported. We use a measurable piecewise extension to establish
AE-measurability of the original density, and apply the actual Bochner
integral theorem for absolutely summable series. No new custom axioms.
-/

def circleSupport : Set ℂ := {z | ‖z‖ = 1}

theorem circleSupport_measurable : MeasurableSet circleSupport :=
  (isClosed_eq (continuous_norm : Continuous fun z : ℂ => ‖z‖)
    continuous_const).measurableSet

theorem circleTerm_continuous (c : ℕ → ℂ) (b : ℝ) (j : ℕ) :
    Continuous (circleTerm c b j) := by
  change Continuous (fun z : ℂ => circleTerm c b j z)
  by_cases hj : j = 0
  · simpa [circleTerm, hj] using
      (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  · simp only [circleTerm, if_neg hj]
    fun_prop

theorem circleSeries_continuousOn (c : ℕ → ℂ) (b : ℝ)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    ContinuousOn (circleSeries c b) circleSupport := by
  unfold circleSeries
  apply continuousOn_tsum (fun j => (circleTerm_continuous c b j).continuousOn) hw
  intro j z hz
  exact circleTerm_norm_le c b j z hz

theorem circleDensity_continuousOn (c : ℕ → ℂ) (b : ℝ)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    ContinuousOn (circleDensity c b) circleSupport := by
  have hr : ContinuousOn (fun z : ℂ => (circleSeries c b z).re) circleSupport :=
    Complex.continuous_re.comp_continuousOn (circleSeries_continuousOn c b hw)
  unfold circleDensity
  exact continuousOn_const.add (continuousOn_const.mul hr)

/-- Measurability on the support suffices; no assertion about convergence of
the original power series outside the unit circle is needed. -/
private theorem circle_aemeasurable {E : Type} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E]
    (B : CircleFourierBase) (f : ℂ → E)
    (hf : ContinuousOn f circleSupport) : AEMeasurable f B.measure := by
  classical
  have hm : Measurable (circleSupport.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const circleSupport_measurable
  refine hm.aemeasurable.congr ?_
  filter_upwards [B.onCircle] with z hz
  have hz' : z ∈ circleSupport := hz
  simp [Set.piecewise, hz']

theorem circleDensity_aemeasurable (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    AEMeasurable (circleDensity c b) B.measure :=
  circle_aemeasurable B _ (circleDensity_continuousOn c b hw)

theorem harmonicTerm_eq (c : ℕ → ℂ) (b : ℝ) (j k : ℕ) (z : ℂ) :
    harmonicTerm c b j k z =
      (circleTerm c b j z + star (circleTerm c b j z)) * z ^ k := by
  by_cases hj : j = 0
  · simp [harmonicTerm, circleTerm, hj]
  · simp only [harmonicTerm, circleTerm, if_neg hj, star_mul, star_pow, star_star, pow_add]
    <;> ring

def densityCorrection (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((2 * (circleSeries c b z).re : ℝ) : ℂ) * z ^ k

theorem harmonic_hasSum (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ = 1)
    (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    HasSum (fun j => harmonicTerm c b j k z) (densityCorrection c b k z) := by
  have hs : HasSum (fun j => circleTerm c b j z) (circleSeries c b z) :=
    (circleSeries_summable c b z hz hw).hasSum
  have hc : HasSum (fun j => star (circleTerm c b j z))
      (star (circleSeries c b z)) := by
    change HasSum (fun j => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (circleTerm c b j z))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (circleSeries c b z))
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hs
  have he : circleSeries c b z + star (circleSeries c b z) =
      ((2 * (circleSeries c b z).re : ℝ) : ℂ) := by
    simpa only [Complex.star_def] using Complex.add_conj (circleSeries c b z)
  unfold densityCorrection
  rw [← he]
  simp_rw [harmonicTerm_eq]
  exact (hs.add hc).mul_right _

theorem harmonic_norm_le (c : ℕ → ℂ) (b : ℝ) (j k : ℕ) (z : ℂ)
    (hz : ‖z‖ = 1) :
    ‖harmonicTerm c b j k z‖ ≤ 2 * ‖weightedCoefficient c b j‖ := by
  rw [harmonicTerm_eq, norm_mul, norm_pow, hz, one_pow, mul_one]
  calc
    ‖circleTerm c b j z + star (circleTerm c b j z)‖ ≤
        ‖circleTerm c b j z‖ + ‖star (circleTerm c b j z)‖ :=
      norm_add_le _ _
    _ = 2 * ‖circleTerm c b j z‖ := by simp [two_mul]
    _ ≤ 2 * ‖weightedCoefficient c b j‖ :=
      mul_le_mul_of_nonneg_left (circleTerm_norm_le c b j z hz) (by norm_num)

theorem harmonic_integrable (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (j k : ℕ) : Integrable (harmonicTerm c b j k) B.measure := by
  change Integrable (fun z : ℂ => harmonicTerm c b j k z) B.measure
  by_cases hj : j = 0
  · simp [harmonicTerm, hj]
  · simp only [harmonicTerm, if_neg hj]
    exact ((B.mixedIntegrable j k).const_mul (weightedCoefficient c b j)).add
      ((B.powerIntegrable (j + k)).const_mul (star (weightedCoefficient c b j)))

theorem harmonic_integral_norm_le (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (j k : ℕ) :
    (∫ z : ℂ, ‖harmonicTerm c b j k z‖ ∂B.measure) ≤
      2 * ‖weightedCoefficient c b j‖ := by
  letI : IsProbabilityMeasure B.measure := B.probability
  calc
    _ ≤ ∫ _ : ℂ, 2 * ‖weightedCoefficient c b j‖ ∂B.measure := by
      apply integral_mono_ae (harmonic_integrable c b B j k).norm (integrable_const _)
      filter_upwards [B.onCircle] with z hz
      exact harmonic_norm_le c b j k z hz
    _ = _ := by simp

theorem densityCorrection_continuousOn (c : ℕ → ℂ) (b : ℝ) (k : ℕ)
    (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    ContinuousOn (densityCorrection c b k) circleSupport := by
  have hr : ContinuousOn (fun z : ℂ => (circleSeries c b z).re) circleSupport :=
    Complex.continuous_re.comp_continuousOn (circleSeries_continuousOn c b hw)
  have ht : ContinuousOn (fun z : ℂ => 2 * (circleSeries c b z).re) circleSupport :=
    continuousOn_const.mul hr
  unfold densityCorrection
  exact (Complex.continuous_ofReal.comp_continuousOn ht).mul
    ((continuous_id.pow k).continuousOn)

theorem densityCorrection_norm_le (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ = 1)
    (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    ‖densityCorrection c b k z‖ ≤ 2 * weightMass c b := by
  have hn : ‖circleSeries c b z‖ ≤ weightMass c b :=
    tsum_of_norm_bounded hw.hasSum (fun j => circleTerm_norm_le c b j z hz)
  rw [densityCorrection, norm_mul, norm_pow, hz, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hn) (by norm_num)

theorem densityCorrection_integrable (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (k : ℕ) (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    Integrable (densityCorrection c b k) B.measure := by
  letI : IsProbabilityMeasure B.measure := B.probability
  refine (integrable_const (2 * weightMass c b)).mono'
    (circle_aemeasurable B _ (densityCorrection_continuousOn c b k hw)).aestronglyMeasurable ?_
  filter_upwards [B.onCircle] with z hz
  exact densityCorrection_norm_le c b k z hz hw

/-- This is the previously external series-integration step, proved with
summable integral norms and the genuine Bochner integration theorem. -/
theorem densityCorrection_integral (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (k : ℕ) (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    (∫ z : ℂ, densityCorrection c b k z ∂B.measure) =
      ∑' j : ℕ, ∫ z : ℂ, harmonicTerm c b j k z ∂B.measure := by
  have hsum : Summable (fun j : ℕ => ∫ z : ℂ, ‖harmonicTerm c b j k z‖ ∂B.measure) := by
    apply Summable.of_nonneg_of_le
      (fun j => integral_nonneg (fun z => norm_nonneg (harmonicTerm c b j k z)))
      (fun j => harmonic_integral_norm_le c b B j k) (hw.mul_left 2)
  calc
    _ = ∫ z : ℂ, ∑' j : ℕ, harmonicTerm c b j k z ∂B.measure := by
      apply integral_congr_ae
      filter_upwards [B.onCircle] with z hz
      exact (harmonic_hasSum c b k z hz hw).tsum_eq.symm
    _ = _ := (integral_tsum_of_summable_integral_norm
      (fun j => harmonic_integrable c b B j k) hsum).symm

theorem density_split (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ) :
    circleDensity c b z • z ^ k =
      ((1 + 2 * weightMass c b : ℝ) : ℂ) * z ^ k +
        densityCorrection c b k z := by
  rw [Complex.real_smul]
  unfold circleDensity densityCorrection
  rw [Complex.ofReal_add]
  ring

theorem densityExpansion_native (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (k : ℕ) (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    (∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure) =
      ((1 + 2 * weightMass c b : ℝ) : ℂ) * (∫ z : ℂ, z ^ k ∂B.measure) +
        ∑' j : ℕ, ∫ z : ℂ, harmonicTerm c b j k z ∂B.measure := by
  simp_rw [density_split]
  rw [integral_add ((B.powerIntegrable k).const_mul _) (densityCorrection_integrable c b B k hw),
    integral_const_mul, densityCorrection_integral c b B k hw]

theorem densityMoment_native (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (k : ℕ) (hk : 0 < k)
    (hw : Summable (fun j : ℕ => ‖weightedCoefficient c b j‖)) :
    (∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure) =
      weightedCoefficient c b k := by
  rw [densityExpansion_native c b B k hw, B.positivePowerZero k hk, mul_zero, zero_add]
  simp_rw [harmonicIntegral c b B _ k hk]
  simp

/-- Construct the actual finite measure using only summability and the
normalized Fourier base. No DensityFourierExchange field is needed. -/
def circleMomentWitness_native (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    CircleMomentWitness c b where
  measure := densityMeasure c b B
  finite := densityMeasure_finite c b B hw
  onCircle := by
    unfold densityMeasure
    apply (ae_withDensity_iff' (circleDensity_aemeasurable c b B hw).ennreal_ofReal).2
    filter_upwards [B.onCircle] with z hz
    exact fun _ => hz
  moments := by
    intro k hk
    symm
    unfold densityMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (circleDensity_aemeasurable c b B hw).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure := by
        apply integral_congr_ae
        filter_upwards [B.onCircle] with z hz
        have hn : 0 ≤ circleDensity c b z := by
          linarith [(circleDensity_bounds c b z hz hw).1]
        rw [ENNReal.toReal_ofReal hn]
      _ = weightedCoefficient c b k := densityMoment_native c b B k hk hw

theorem circleMoments_of_weightedL1_native (c : ℕ → ℂ)
    (h : WeightedL1 c) : CircleMoments c :=
  fun b hb => ⟨circleMomentWitness_native c b nativeCircleFourierBase (h b hb)⟩

theorem circleMoments_iff_weightedL1_native (c : ℕ → ℂ) :
    CircleMoments c ↔ WeightedL1 c :=
  ⟨fun h => weightedL1_of_subexponential c
      (subexponential_of_positivePairs c (positivePairs_of_circleMoments c h)),
    circleMoments_of_weightedL1_native c⟩

theorem circleMoments_iff_weightedL2_native (c : ℕ → ℂ) :
    CircleMoments c ↔ WeightedL2 c :=
  (circleMoments_iff_weightedL1_native c).trans (weightedL2_iff_weightedL1 c).symm

def AutomorphicCircleMoments (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, CircleMoments (finitePrimeLaguerre A D)

theorem automorphicCircleMoments_iff_weightedL2 (A : AutomorphicData) :
    AutomorphicCircleMoments A ↔ AutomorphicWeightedL2 A := by
  constructor
  · intro h D
    exact (circleMoments_iff_weightedL2_native _).mp (h D)
  · intro h D
    exact (circleMoments_iff_weightedL2_native _).mpr (h D)

theorem GRAND_RH_COMPLETED_FROM_CIRCLE_MOMENTS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U) (tail : ExponentialTail A)
    (obs : TaylorObstruction A) (h : AutomorphicCircleMoments A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U E tail obs
    ((automorphicCircleMoments_iff_weightedL2 A).mp h)

theorem completedRH_iff_automorphicCircleMoments
    (A : AutomorphicData) (C : CompletedData A)
    (tail : ExponentialTail A) (obs : TaylorObstruction A)
    (control : NoRightZeroTaylorControl A) (exactRight : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicCircleMoments A :=
  (completedRH_iff_automorphicWeightedL2 A C tail obs control exactRight).trans
    (automorphicCircleMoments_iff_weightedL2 A).symm

end GrandRHNativeDensity
end LanglandsAssembly
