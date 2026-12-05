import LanglandsAssembly.GrandRHHVRGermContinuation
import LanglandsAssembly.ATierableAxiomEndpoints
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace LanglandsAssembly.GrandRHHVRActualMomentReadout

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
open GrandRHHVRGermContinuation

/-!
# Actual normalized HVR moments and the exact squared-completion germ

Historical source:
Hilber-Vector-Resolvent-Theory@29249c8ff158e97b20475320323206a29626e3b5
RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean
RH_HilbertLimit/Bernstein.lean

The actual normalized moments are the derivatives of the genuine squared
completion logarithmic derivative, divided by the historical sign, factorial
and kappa scale. The positive measure is taken from the existing endpoint.

The proof constructs the convergent Taylor series of the literal integral
resolvent, proves both directions of the germ/moment equivalence, and gives
a triangular inversion of the historical zeroth Bernstein cells. It does
not identify an arbitrary automorphic datum with the one principal HVR
endpoint. Such a family readout is an explicit hypothesis.

No new axiom declarations or target-RH inhabitant.
-/

def actualThetaLogDerivative (Θ : ℂ → ℂ) (y : ℂ) : ℂ :=
  deriv Θ y / Θ y

def originTaylor (Θ : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (actualThetaLogDerivative Θ) 0 / (n.factorial : ℂ)

def momentScale (κ : ℝ) (n : ℕ) : ℂ :=
  (κ : ℂ) * (-(κ : ℂ)) ^ n

def actualNormalizedComplexMoment (κ : ℝ) (Θ : ℂ → ℂ) (n : ℕ) : ℂ :=
  originTaylor Θ n / momentScale κ n

def hvrOriginCoefficient (H : HVRPositiveResolvent) (n : ℕ) : ℂ :=
  momentScale H.actualKappa n * (H.actualNormalizedMoment n : ℂ)

theorem momentScale_ne_zero {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    momentScale κ n ≠ 0 := by
  have hn : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  exact mul_ne_zero hn (pow_ne_zero _ (neg_ne_zero.mpr hn))

theorem actualThetaLogDerivative_analyticAt (Θ : ℂ → ℂ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0) :
    AnalyticAt ℂ (actualThetaLogDerivative Θ) 0 :=
  (hΘ.analyticAt 0).deriv.div (hΘ.analyticAt 0) h0

private theorem support_ae' (H : HVRPositiveResolvent) :
    ∀ᵐ q ∂H.sigma, q ∈ Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  exact (mem_ae_iff_prob_eq_one (μ := H.sigma) measurableSet_Icc).2
    H.support_on_unit_interval

/-- On the origin disk the exact measure resolvent has the historical
normalized moments as its Taylor coefficients, with no derivative-interchange
provider. The proof uses a geometric series and absolute integrability. -/
theorem STIELTJES_ORIGIN_HAS_SUM (H : HVRPositiveResolvent)
    (y : ℂ) (hy : ‖(H.actualKappa : ℂ) * y‖ < 1) :
    HasSum (fun n : ℕ => hvrOriginCoefficient H n * y ^ n) (stieltjes H y) := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  let v : ℂ := -(H.actualKappa : ℂ) * y
  have hv : ‖v‖ < 1 := by
    simpa only [v, neg_mul, norm_neg] using hy
  let f : ℕ → ℝ → ℂ := fun n q => (v * (q : ℂ)) ^ n
  let B : ℕ → ℝ := fun n => ‖v‖ ^ n
  have hae := support_ae' H
  have hqnorm : ∀ q ∈ Icc (0 : ℝ) 1, ‖(q : ℂ)‖ ≤ 1 := by
    intro q hq
    simpa only [Complex.norm_real, Real.norm_of_nonneg hq.1] using hq.2
  have hb : ∀ n : ℕ, ∀ᵐ q ∂H.sigma, ‖f n q‖ ≤ B n := by
    intro n
    filter_upwards [hae] with q hq
    dsimp [f, B]
    rw [norm_pow, norm_mul]
    apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hqnorm q hq) (norm_nonneg v)
  have hi : ∀ n : ℕ, Integrable (f n) H.sigma := by
    intro n
    have hm : Continuous (f n) := by
      dsimp [f]
      fun_prop
    exact (integrable_const (B n)).mono' hm.aestronglyMeasurable (hb n)
  have hsB : Summable B :=
    summable_geometric_of_abs_lt_one (by
      simpa only [abs_of_nonneg (norm_nonneg v)] using hv)
  have hsI : Summable (fun n : ℕ => ∫ q : ℝ, ‖f n q‖ ∂H.sigma) := by
    apply hsB.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have h := integral_mono_ae (hi n).norm (integrable_const (B n)) (hb n)
    simpa [integral_const, Measure.real, measure_univ] using h
  have hsum := hasSum_integral_of_summable_integral_norm hi hsI
  have hintegral :
      (∫ q : ℝ, ∑' n, f n q ∂H.sigma) =
        ∫ q : ℝ, stieltjesKernel H.actualKappa y q ∂H.sigma := by
    apply integral_congr_ae
    filter_upwards [hae] with q hq
    have hn : ‖v * (q : ℂ)‖ < 1 := by
      rw [norm_mul]
      exact (by
        calc
          ‖v‖ * ‖(q : ℂ)‖ ≤ ‖v‖ * 1 :=
            mul_le_mul_of_nonneg_left (hqnorm q hq) (norm_nonneg v)
          _ < 1 := by simpa only [mul_one] using hv)
    have hgeom := (hasSum_geometric_of_norm_lt_one hn).tsum_eq
    change (∑' n : ℕ, (v * (q : ℂ)) ^ n) =
      (stieltjesDenominator H.actualKappa y q)⁻¹
    rw [hgeom]
    congr 1
    dsimp [v, stieltjesDenominator]
    ring
  rw [hintegral] at hsum
  have hscaled := hsum.mul_left (H.actualKappa : ℂ)
  have hterm : (fun n : ℕ => (H.actualKappa : ℂ) *
        ∫ q : ℝ, f n q ∂H.sigma) =
      fun n : ℕ => hvrOriginCoefficient H n * y ^ n := by
    funext n
    have hf : (fun q : ℝ => f n q) =
        fun q : ℝ => v ^ n * ((q ^ n : ℝ) : ℂ) := by
      funext q
      simp only [f, mul_pow, Complex.ofReal_pow]
    rw [hf, integral_const_mul, integral_complex_ofReal, H.moments n]
    unfold hvrOriginCoefficient momentScale
    dsimp [v]
    rw [mul_pow]
    ring
  rw [hterm] at hscaled
  exact hscaled

theorem STIELTJES_ORIGIN_POWER_SERIES (H : HVRPositiveResolvent) :
    HasFPowerSeriesAt (stieltjes H)
      (FormalMultilinearSeries.ofScalars ℂ (hvrOriginCoefficient H)) 0 := by
  have hc : Continuous (fun y : ℂ => ‖(H.actualKappa : ℂ) * y‖) := by
    fun_prop
  have he : ∀ᶠ y : ℂ in 𝓝 0, ‖(H.actualKappa : ℂ) * y‖ < 1 :=
    (hc.tendsto 0).eventually (by
      simpa only [mul_zero, norm_zero] using
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  apply hasFPowerSeriesAt_iff'.mpr
  filter_upwards [he] with y hy
  simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul, mul_comm] using STIELTJES_ORIGIN_HAS_SUM H y hy

/-- Exact analytic equivalence, not just agreement of formal coefficients.
It also records the reverse implication from the existing HVR germ. -/
theorem HVR_GERM_IFF_ORIGIN_TAYLOR (H : HVRPositiveResolvent)
    (Θ : ℂ → ℂ) (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0) :
    actualThetaLogDerivative Θ =ᶠ[𝓝 (0 : ℂ)] stieltjes H ↔
      ∀ n : ℕ, originTaylor Θ n = hvrOriginCoefficient H n := by
  have hA := actualThetaLogDerivative_analyticAt Θ hΘ h0
  have hp : HasFPowerSeriesAt (actualThetaLogDerivative Θ)
      (FormalMultilinearSeries.ofScalars ℂ (originTaylor Θ)) 0 :=
    hA.hasFPowerSeriesAt
  have hq := STIELTJES_ORIGIN_POWER_SERIES H
  constructor
  · intro h n
    have he := hp.eq_formalMultilinearSeries_of_eventually hq h
    have hh := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using hh
  · intro h
    have he : (FormalMultilinearSeries.ofScalars ℂ (originTaylor Θ)) =
        FormalMultilinearSeries.ofScalars ℂ (hvrOriginCoefficient H) := by
      rw [show originTaylor Θ = hvrOriginCoefficient H from funext h]
    rw [he] at hp
    filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with y hy hz
    exact hy.unique hz

theorem NORMALIZED_MOMENT_IFF_ORIGIN_TAYLOR
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ) :
    (∀ n : ℕ, actualNormalizedComplexMoment H.actualKappa Θ n =
      (H.actualNormalizedMoment n : ℂ)) ↔
      ∀ n : ℕ, originTaylor Θ n = hvrOriginCoefficient H n := by
  constructor
  · intro h n
    have hn := (div_eq_iff (momentScale_ne_zero H.actualKappa_pos n)).mp (h n)
    simpa only [hvrOriginCoefficient, mul_comm] using hn
  · intro h n
    unfold actualNormalizedComplexMoment
    apply (div_eq_iff (momentScale_ne_zero H.actualKappa_pos n)).mpr
    simpa only [hvrOriginCoefficient, mul_comm] using h n

theorem HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS
    (H : HVRPositiveResolvent) (Θ : ℂ → ℂ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0) :
    actualThetaLogDerivative Θ =ᶠ[𝓝 (0 : ℂ)] stieltjes H ↔
      ∀ n : ℕ, actualNormalizedComplexMoment H.actualKappa Θ n =
        (H.actualNormalizedMoment n : ℂ) :=
  (HVR_GERM_IFF_ORIGIN_TAYLOR H Θ hΘ h0).trans
    (NORMALIZED_MOMENT_IFF_ORIGIN_TAYLOR H Θ).symm

/-- The historical Bernstein zeroth cell, applied to complex moments to
retain any imaginary discrepancy of the actual completed-function germ. -/
def zerothBernsteinCell (u : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (N + 1),
    (-1 : ℂ) ^ r * (Nat.choose N r : ℂ) * u r

/-- A triangular finite argument: equality of all zeroth cells is
equivalent to equality of all original moments. No matrix inversion,
growth assumption or infinite-series interchange is involved. -/
theorem ZEROTH_BERNSTEIN_CELL_INJECTIVE :
    Function.Injective zerothBernsteinCell := by
  intro u v h
  funext N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hprefix :
        (∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * (Nat.choose N r : ℂ) * u r) =
          ∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * (Nat.choose N r : ℂ) * v r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [ih r (Finset.mem_range.mp hr)]
    have he := congrFun h N
    unfold zerothBernsteinCell at he
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hprefix] at he
    simp only [Nat.choose_self, Nat.cast_one, mul_one] at he
    exact mul_left_cancel₀ (pow_ne_zero N (by norm_num : (-1 : ℂ) ≠ 0))
      (add_left_cancel he)

theorem HVR_GERM_IFF_ACTUAL_ZEROTH_CELLS (H : HVRPositiveResolvent)
    (Θ : ℂ → ℂ) (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0) :
    actualThetaLogDerivative Θ =ᶠ[𝓝 (0 : ℂ)] stieltjes H ↔
      ∀ N : ℕ,
        zerothBernsteinCell (actualNormalizedComplexMoment H.actualKappa Θ) N =
          zerothBernsteinCell (fun n => (H.actualNormalizedMoment n : ℂ)) N := by
  rw [HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS H Θ hΘ h0]
  constructor
  · intro h N
    rw [show actualNormalizedComplexMoment H.actualKappa Θ =
      (fun n => (H.actualNormalizedMoment n : ℂ)) from funext h]
  · intro h n
    exact congrFun (ZEROTH_BERNSTEIN_CELL_INJECTIVE (funext h)) n

/-- Reuse the registered principal HVR axiom for an exactly matched
completion only. This does not lift that single endpoint to all data. -/
theorem COMPLETED_ZERO_LINE_OF_REGISTERED_HVR_ZEROTH_CELLS
    (F Θ : ℂ → ℂ) (m : ℕ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (hCell : ∀ N : ℕ,
      zerothBernsteinCell (actualNormalizedComplexMoment
        ATierableAxiomEndpoints.hvrResolventEndpoint.actualKappa Θ) N =
        zerothBernsteinCell (fun n =>
          (ATierableAxiomEndpoints.hvrResolventEndpoint.actualNormalizedMoment n : ℂ)) N) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 := by
  let H := ATierableAxiomEndpoints.hvrResolventEndpoint
  have hg := (HVR_GERM_IFF_ACTUAL_ZEROTH_CELLS H Θ hΘ h0).mpr hCell
  exact SQUARED_HVR_GERM_TO_COMPLETED_ZERO_LINE H F Θ m hΘ h0 hSquare hg

/-- Datumwise square geometry, kept separate from all moment matching. -/
structure AutomorphicHVRMomentGeometry (A : AutomorphicData) (C : CompletedData A) where
  endpoint : A.Datum → HVRPositiveResolvent
  theta : A.Datum → ℂ → ℂ
  centralOrder : A.Datum → ℕ
  thetaEntire : ∀ D, Differentiable ℂ (theta D)
  thetaOriginNonzero : ∀ D, theta D 0 ≠ 0
  exactSquare : ∀ D s, C.completion D s =
    (s - (1 / 2 : ℂ)) ^ (2 * centralOrder D) * theta D ((s - (1 / 2 : ℂ)) ^ 2)

def ActualMomentReadout {A : AutomorphicData} {C : CompletedData A}
    (G : AutomorphicHVRMomentGeometry A C) : Prop :=
  ∀ D n, actualNormalizedComplexMoment (G.endpoint D).actualKappa (G.theta D) n =
    ((G.endpoint D).actualNormalizedMoment n : ℂ)

def ActualZerothCellReadout {A : AutomorphicData} {C : CompletedData A}
    (G : AutomorphicHVRMomentGeometry A C) : Prop :=
  ∀ D N, zerothBernsteinCell (actualNormalizedComplexMoment
      (G.endpoint D).actualKappa (G.theta D)) N =
    zerothBernsteinCell (fun n => ((G.endpoint D).actualNormalizedMoment n : ℂ)) N

theorem actualMomentReadout_iff_actualZerothCellReadout
    {A : AutomorphicData} {C : CompletedData A} (G : AutomorphicHVRMomentGeometry A C) :
    ActualMomentReadout G ↔ ActualZerothCellReadout G := by
  constructor
  · intro h D N
    rw [show actualNormalizedComplexMoment (G.endpoint D).actualKappa (G.theta D) =
      (fun n => ((G.endpoint D).actualNormalizedMoment n : ℂ)) from funext (h D)]
  · intro h D n
    exact congrFun (ZEROTH_BERNSTEIN_CELL_INJECTIVE (funext (h D))) n

def AutomorphicHVRMomentGeometry.toSquaredGerm
    {A : AutomorphicData} {C : CompletedData A}
    (G : AutomorphicHVRMomentGeometry A C) (h : ActualMomentReadout G) :
    AutomorphicHVRSquaredGerm A C where
  endpoint := G.endpoint
  theta := G.theta
  centralOrder := G.centralOrder
  thetaEntire := G.thetaEntire
  thetaOriginNonzero := G.thetaOriginNonzero
  exactSquare := G.exactSquare
  actualGerm D := (HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS
    (G.endpoint D) (G.theta D) (G.thetaEntire D) (G.thetaOriginNonzero D)).mpr (h D)

theorem GRAND_RH_COMPLETED_FROM_ACTUAL_HVR_MOMENTS
    (A : AutomorphicData) (C : CompletedData A)
    (G : AutomorphicHVRMomentGeometry A C) (h : ActualMomentReadout G) :
    GRAND_RH_COMPLETED C :=
  GRAND_RH_COMPLETED_FROM_HVR_SQUARED_GERM A C (G.toSquaredGerm h)

theorem GRAND_RH_ON_FROM_ACTUAL_HVR_ZEROTH_CELLS
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : GermPairZeroCoverage C U)
    (G : AutomorphicHVRMomentGeometry A C) (h : ActualZerothCellReadout G) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_ON_FROM_HVR_PAIRED_SQUARED_GERM A C U coverage
    (G.toSquaredGerm ((actualMomentReadout_iff_actualZerothCellReadout G).mpr h))

#print axioms STIELTJES_ORIGIN_HAS_SUM
#print axioms HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS
#print axioms ZEROTH_BERNSTEIN_CELL_INJECTIVE
#print axioms HVR_GERM_IFF_ACTUAL_ZEROTH_CELLS
#print axioms COMPLETED_ZERO_LINE_OF_REGISTERED_HVR_ZEROTH_CELLS
#print axioms GRAND_RH_ON_FROM_ACTUAL_HVR_ZEROTH_CELLS

end LanglandsAssembly.GrandRHHVRActualMomentReadout
