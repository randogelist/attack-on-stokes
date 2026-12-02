import AHVRPrimeLocalPoles
import AHVRPrimeGermWitness
import AHVRCharacterZeroFree
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import RiemannHypothesis.Xi.Pullback

open Complex OverflowResidueRH
open scoped ComplexConjugate

private theorem entireRiemannXi_logDeriv_re_eq_zero_of_re_eq_half {z : ℂ} (hz : z.re = 1 / 2) :
    (logDeriv entireRiemannXi z).re = 0 := by
  let t := z.im
  have hsch := EntireXiPullback_schwarz
    (EntireRiemannXiRegularity_of_schwarz EntireXi.schwarzReflection_holds)
  have hfun : conj ∘ EntireXiPullback ∘ conj = EntireXiPullback := by
    funext w
    change star (EntireXiPullback (star w)) = EntireXiPullback w
    rw [hsch]
    simp
  have hd := congrArg (fun f : ℂ → ℂ => deriv f (t : ℂ)) hfun
  rw [deriv_conj_conj] at hd
  have hdim : (deriv EntireXiPullback (t : ℂ)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using hd)
  have hvim : (EntireXiPullback (t : ℂ)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa using (hsch (t : ℂ)).symm)
  have him : (logDerivativeResponse EntireXiPullback (t : ℂ)).im = 0 := by
    simp [logDerivativeResponse, Complex.div_im, hdim, hvim]
  rw [EntireXiPullback_logDeriv_chain_rule] at him
  have hshift : (1 / 2 : ℂ) + I * (t : ℂ) = z := by
    apply Complex.ext <;> norm_num [t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hz]
  rw [hshift] at him
  simpa [logDeriv, Complex.mul_im] using him

namespace AHVR.PrimeReconstruction

open scoped Topology CompactlySupported
open Filter Set MeasureTheory

theorem principal_zeroStatistic_from_logDerivative (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (exactResponse (1 : DirichletCharacter ℂ 1) X) f) atTop
      (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) := by
  let χ : DirichletCharacter ℂ 1 := 1
  apply zeroStatistic_from_symmetric_logDerivative χ _ _ f
  · intro t _
    have hF : Character.completion χ = OverflowResidueRH.entireRiemannXi := by
      funext s
      simp [χ, Character.completion]
    change (logDeriv (Character.completion χ) (criticalPoint t)).re = 0
    rw [hF]
    apply entireRiemannXi_logDeriv_re_eq_zero_of_re_eq_half
    simp [criticalPoint, Complex.mul_re]
  · intro X hX
    have hp := responsePoint_continuous X
    have hd := Character.completion_differentiable χ
    have hn (t : ℝ) : Character.completion χ (responsePoint X t) ≠ 0 :=
      Character.completion_ne_zero_right χ (show 1/2 < 1/2 + width X by linarith [width_pos hX])
    exact Complex.continuous_re.comp ((hd.deriv.continuous.comp hp).div (hd.continuous.comp hp) hn)

end AHVR.PrimeReconstruction

namespace AHVR
open PrimeReconstruction

/-- Continuation at conductor one, with the boundary integral identified by the local principal parts of xi. -/
theorem principal_zeroCountingMeasure_from_continuedPrimePowers :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hd : DifferentiableOn ℂ (characterResponse χ) responseHalfPlane := by
    intro s hs
    have ha := (Character.completion_differentiable χ).analyticAt s
    exact (ha.deriv.div ha (Character.completion_ne_zero_right χ hs)).differentiableAt.differentiableWithinAt
  have he : EulerNormalizedPrimeLimit χ (characterResponse χ) :=
    fun _ hs => correctedResponse_tendsto_euler χ DirichletCharacter.isPrimitive_one_level_one hs
  exact ⟨characterResponse χ, hd, he,
    fun _ hg hinit => eulerNormalizedPrimeLimit_unique χ hd hg he hinit,
    principal_zeroStatistic_from_logDerivative⟩

end AHVR
