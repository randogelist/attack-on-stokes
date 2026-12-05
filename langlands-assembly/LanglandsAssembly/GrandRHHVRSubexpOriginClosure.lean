import LanglandsAssembly.GrandRHHVRSubexponentialCharts

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace LanglandsAssembly.GrandRHHVRSubexponentialCharts

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
open GrandRHHVRGermContinuation GrandRHHVRActualMomentReadout

/-!
# Exact origin readout from the actual derivative series

The preceding chart receiver exposed ActualBinomialOriginReadout as a
separate hypothesis. The proof here constructs it from the actual
logarithmic derivative's convergent Taylor series and the proved absolute
double-series regrouping. No new axiom or positive measure is introduced.

This is a source candidate; all new proof terms still require native
verification in the pinned package.
-/

theorem ACTUAL_BINOMIAL_ORIGIN_READOUT_OF_SUBEXP
    (κ : ℝ) (Θ : ℂ → ℂ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgrowth : ComplexRowSubexponential (actualNormalizedComplexMoment κ Θ)) :
    ActualBinomialOriginReadout κ Θ := by
  intro z hz hz1
  let u := actualNormalizedComplexMoment κ Θ
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hA := actualThetaLogDerivative_analyticAt Θ hΘ h0
  have hp : HasFPowerSeriesAt (actualThetaLogDerivative Θ)
      (FormalMultilinearSeries.ofScalars ℂ (originTaylor Θ)) 0 :=
    hA.hasFPowerSeriesAt
  have hsum : ∀ᶠ y : ℂ in 𝓝 0,
      HasSum (fun n : ℕ => originTaylor Θ n * y ^ n)
        (actualThetaLogDerivative Θ y) := by
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul] using hy
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hc : Tendsto (inverseBinomialChart κ z) (𝓝 0) (𝓝 0) := by
    have hh := ((inverseBinomialChart_analytic κ z hκ) 0 hzero).continuousAt
    simpa [inverseBinomialChart] using hh
  have hs : ∀ᶠ t : ℂ in 𝓝 0,
      HasSum (fun n : ℕ => originTaylor Θ n *
        (inverseBinomialChart κ z t) ^ n)
        (actualThetaLogDerivative Θ (inverseBinomialChart κ z t)) :=
    hc.eventually hsum
  have hsmall : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 / 16 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [hs, hsmall] with t htaylor ht
  have ht1 : ‖t‖ < 1 := ht.trans (by norm_num)
  have hden : 1 - t ≠ 0 := by
    intro he
    have he' : t = 1 := (sub_eq_zero.mp he).symm
    simpa [he'] using ht1
  have hpair := PAIR_BINOMIAL_TERM_SUMMABLE u z t hz ht hgrowth
  have hregroup := BINOMIAL_SERIES_TSUM u z t ht1 hpair
  have hscaled := htaylor.mul_left ((κ : ℂ)⁻¹)
  have hcoord : (-(κ : ℂ)) * inverseBinomialChart κ z t =
      ((z - 1) * t) / (1 - t) := by
    unfold inverseBinomialChart
    field_simp [hk, hden] <;> ring
  have hcoeff : ∀ n : ℕ, originTaylor Θ n = u n * momentScale κ n := by
    intro n
    change originTaylor Θ n =
      (originTaylor Θ n / momentScale κ n) * momentScale κ n
    exact (div_mul_cancel₀ _ (momentScale_ne_zero hκ n)).symm
  have hterms :
      (fun n : ℕ => (κ : ℂ)⁻¹ *
        (originTaylor Θ n * (inverseBinomialChart κ z t) ^ n)) =
      (fun n : ℕ => u n * (((z - 1) * t) / (1 - t)) ^ n) := by
    funext n
    rw [hcoeff n, momentScale]
    calc
      _ = u n * ((-(κ : ℂ)) ^ n * (inverseBinomialChart κ z t) ^ n) := by
        field_simp [hk] <;> ring
      _ = _ := by rw [← mul_pow, hcoord]
  rw [hterms] at hscaled
  change chartGeneratingFunction u z t =
    ((κ : ℂ) * (1 - t))⁻¹ *
      actualThetaLogDerivative Θ (inverseBinomialChart κ z t)
  rw [hregroup, hscaled.tsum_eq]
  field_simp [hk, hden] <;> ring

/-- Only the actual complex row-growth estimate and the square geometry
remain. No separate germ readout, positivity, moment reality, or HVR
endpoint inhabitant is required. -/
theorem ACTUAL_SQUARED_COMPLETION_ZERO_LINE_OF_SUBEXP
    (F Θ : ℂ → ℂ) (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (hgrowth : ComplexRowSubexponential (actualNormalizedComplexMoment κ Θ)) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 :=
  SQUARED_COMPLETION_ZERO_LINE_OF_HVR_SUBEXP F Θ m κ hκ hΘ h0 hSquare hgrowth
    (ACTUAL_BINOMIAL_ORIGIN_READOUT_OF_SUBEXP κ Θ hκ hΘ h0 hgrowth)

theorem GRAND_RH_ON_FROM_INTRINSIC_COMPLEX_ROW_SUBEXP
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : GermPairZeroCoverage C U) (S : ActualSubexpSquareData A C)
    (hgrowth : ∀ D, ComplexRowSubexponential
      (actualNormalizedComplexMoment (S.scale D) (S.theta D))) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_ON_FROM_ACTUAL_COMPLEX_ROW_SUBEXP A C U coverage S hgrowth
    (fun D => ACTUAL_BINOMIAL_ORIGIN_READOUT_OF_SUBEXP
      (S.scale D) (S.theta D) (S.scalePos D) (S.thetaEntire D)
      (S.thetaOriginNonzero D) (hgrowth D))

#print axioms ACTUAL_BINOMIAL_ORIGIN_READOUT_OF_SUBEXP
#print axioms ACTUAL_SQUARED_COMPLETION_ZERO_LINE_OF_SUBEXP
#print axioms GRAND_RH_ON_FROM_INTRINSIC_COMPLEX_ROW_SUBEXP

end LanglandsAssembly.GrandRHHVRSubexponentialCharts
