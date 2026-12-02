import AHVRPrimeLocalPoles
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
  apply zeroStatistic_from_symmetric_logDerivative χ _ f
  intro t _
  have hF : Character.completion χ = OverflowResidueRH.entireRiemannXi := by
    funext s
    simp [χ, Character.completion]
  change (logDeriv (Character.completion χ) (criticalPoint t)).re = 0
  rw [hF]
  apply entireRiemannXi_logDeriv_re_eq_zero_of_re_eq_half
  simp [criticalPoint, Complex.mul_re]

end AHVR.PrimeReconstruction
