import Mathlib.Probability.Moments.Covariance
import StrongMeasuremanGaussianModes

/-! The continuous real Fourier coordinates on the smooth data space recover
the independent coefficients of the periodic Gaussian synthesis. -/

namespace StrongMeasureman.TorusGaussian

open MeasureTheory ProbabilityTheory ModifiedNSE TorusModes
open scoped RealInnerProductSpace ENNReal

noncomputable section

abbrev SmoothCode := Measureman.periodicSmoothData 3

private def fieldL2 : SmoothCode →L[ℝ] Lp Vector 2 (volume : Measure (Periodic.Torus 3)) :=
  (ContinuousMap.toLp 2 volume ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (Measureman.periodicSmoothData 3).subtypeL)

/-- Projection against the normalized physical trigonometric vector mode. -/
def fourierReadout (j : Index) : SmoothCode →L[ℝ] ℝ :=
  (innerSL ℝ (fieldL2 (gaussianMode j))).comp fieldL2

theorem fourierReadout_eq_integral (j : Index) (a : SmoothCode) :
    fourierReadout j a = ∫ x, ⟪(gaussianMode j).val.1 x, a.val.1 x⟫ := by
  change ⟪fieldL2 (gaussianMode j), fieldL2 a⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(gaussianMode j).val.1.coeFn_toLp (p := 2) (𝕜 := ℝ) volume,
    a.val.1.coeFn_toLp (p := 2) (𝕜 := ℝ) volume] with x hj ha
  exact congrArg₂ (inner ℝ) hj ha

@[simp] theorem fourierReadout_mode (j h : Index) :
    fourierReadout j (gaussianMode h) = if j = h then 1 else 0 := by
  rw [fourierReadout_eq_integral, gaussianMode_inner]

/-- Every convergent physical mode sum has precisely the given real Fourier
coordinates. This also applies to deterministic coefficient sequences. -/
theorem fourierReadout_hasSum (c : Index → ℝ) (a : SmoothCode)
    (hs : HasSum (fun h => c h • gaussianMode h) a) (j : Index) :
    fourierReadout j a = c j := by
  rw [← ((fourierReadout j).hasSum hs).tsum_eq, tsum_eq_single j]
  · simp
  · intro h hh
    simp [Ne.symm hh]

/-- On any fixed-law almost-sure realization of the mode series, the physical
observable equals the sampled coordinate, including its sign and scale. -/
theorem fourierReadout_ae (A : Sample → SmoothCode)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun h => coefficient h ω • gaussianMode h) (A ω)) (j : Index) :
    (fourierReadout j ∘ A) =ᵐ[standardLaw] coefficient j :=
  hs.mono fun _ hω => fourierReadout_hasSum _ _ hω j

local instance : MeasurableSpace SmoothCode := borel _
local instance : BorelSpace SmoothCode := ⟨rfl⟩

/-- On the pushed-forward smooth field law the physical Fourier observable
has the registered centered Gaussian marginal with its exact variance. -/
theorem map_fourierReadout (A : Sample → SmoothCode) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun h => coefficient h ω • gaussianMode h) (A ω)) (j : Index) :
    (standardLaw.map A).map (fourierReadout j) =
      gaussianReal 0 (Real.exp (-2 * normSq j.1.val)).toNNReal := by
  rw [Measure.map_map (fourierReadout j).continuous.measurable hA]
  exact (Measure.map_congr (fourierReadout_ae A hs j)).trans (map_coefficient j)

/-- The joint physical readout has the law of the whole coefficient vector.
In particular, its coordinates retain their joint independence. -/
theorem map_all_fourierReadouts (A : Sample → SmoothCode) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun h => coefficient h ω • gaussianMode h) (A ω)) :
    (standardLaw.map A).map (fun a j => fourierReadout j a) =
      standardLaw.map (fun ω j => coefficient j ω) := by
  rw [Measure.map_map (measurable_pi_lambda _ fun j => (fourierReadout j).continuous.measurable) hA]
  exact Measure.map_congr (hs.mono fun _ h => funext (fourierReadout_hasSum _ _ h))

/-- Covariance of the actual physical Fourier projections on the synthesized
smooth-field law is diagonal in the polarized sine/cosine basis. -/
theorem covariance_fourierReadouts (A : Sample → SmoothCode) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun h => coefficient h ω • gaussianMode h) (A ω))
    (j k : Index) :
    cov[fourierReadout j, fourierReadout k; standardLaw.map A] =
      if j = k then Real.exp (-2 * normSq j.1.val) else 0 := by
  rw [covariance_map (fourierReadout j).continuous.measurable.aestronglyMeasurable
    (fourierReadout k).continuous.measurable.aestronglyMeasurable hA.aemeasurable]
  have hj := fourierReadout_ae A hs j
  have hk := fourierReadout_ae A hs k
  have hcov : cov[fourierReadout j ∘ A, fourierReadout k ∘ A; standardLaw] =
      cov[coefficient j, coefficient k; standardLaw] := by
    unfold covariance
    rw [integral_congr_ae hj, integral_congr_ae hk]
    apply integral_congr_ae
    filter_upwards [hj, hk] with ω h₁ h₂
    rw [h₁, h₂]
  rw [hcov]
  by_cases h : j = k
  · subst k
    simp [covariance_self (measurable_coefficient j).aemeasurable, variance_coefficient]
  · rw [if_neg h]
    have h₂ (l : Index) : MemLp (coefficient l) 2 standardLaw :=
      (memLp_two_iff_integrable_sq (measurable_coefficient l).aestronglyMeasurable).mpr
        (integrable_sq_coefficient l)
    exact (independent_coefficients.indepFun h).covariance_eq_zero (h₂ j) (h₂ k)

#print axioms map_all_fourierReadouts
#print axioms covariance_fourierReadouts

#print axioms fourierReadout_eq_integral
#print axioms fourierReadout_hasSum
#print axioms fourierReadout_ae
#print axioms map_fourierReadout

end
end StrongMeasureman.TorusGaussian
