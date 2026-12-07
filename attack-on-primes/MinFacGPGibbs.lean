import MinFacGP
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Gibbs and logarithmic-slope coordinates for the analytic `minFac` GP

This module remains universal in the integer `N`.  It introduces no selected
Mersenne number, record candidate, progression search, or factor-enumeration
algorithm.

The first spectral moment of the divisor partition function defines a Gibbs
mean.  Ground-state normalization shows that this mean converges to
`Nat.minFac N`.  Differentiating the finite partition function identifies the
same mean with minus one half of the logarithmic derivative of the GP
variance.

Prepared source is not a native work pass or final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Filter

namespace MinFacGP
namespace Analytic

/-- First Laplace moment of the nontrivial-divisor spectrum. -/
def spectralMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∑ q ∈ divisorSupport N,
    (q : ℝ) * Real.exp (-(2 * s) * (q : ℝ))

/-- Ground-state-normalized first spectral moment. -/
def normalizedFirstMoment (N : ℕ) (s : ℝ) : ℝ :=
  ∑ q ∈ divisorSupport N, (q : ℝ) * normalizedTerm N q s

/-- Gibbs expectation of the divisor spectral value. -/
def gibbsMean (N : ℕ) (s : ℝ) : ℝ :=
  spectralMoment N s / variance N s

/-- Ground-state normalization multiplies the first moment by the same
positive factor as the variance. -/
theorem normalizedFirstMoment_eq_exp_mul_spectralMoment
    (N : ℕ) (s : ℝ) :
    normalizedFirstMoment N s =
      Real.exp (2 * s * (Nat.minFac N : ℝ)) * spectralMoment N s := by
  unfold normalizedFirstMoment spectralMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  unfold normalizedTerm
  have hexp :
      Real.exp (-(2 * s) * ((q : ℝ) - (Nat.minFac N : ℝ))) =
        Real.exp (2 * s * (Nat.minFac N : ℝ) +
          (-(2 * s) * (q : ℝ))) := by
    congr 1
    ring
  rw [hexp, Real.exp_add]
  ring

/-- The arithmetic Gibbs mean is unchanged by ground-state normalization. -/
theorem gibbsMean_eq_normalized {N : ℕ} (hN : 1 < N) (s : ℝ) :
    gibbsMean N s =
      normalizedFirstMoment N s / normalizedVariance N s := by
  rw [normalizedFirstMoment_eq_exp_mul_spectralMoment]
  unfold gibbsMean normalizedVariance
  have he : Real.exp (2 * s * (Nat.minFac N : ℝ)) ≠ 0 :=
    Real.exp_ne_zero _
  have hv : variance N s ≠ 0 := (variance_pos hN s).ne'
  field_simp [he, hv]

/-- Each normalized first-moment term converges to its ground-state mass. -/
theorem tendsto_normalizedFirstMomentTerm {N q : ℕ}
    (hq : q ∈ divisorSupport N) :
    Tendsto (fun s : ℝ => (q : ℝ) * normalizedTerm N q s) atTop
      (𝓝 (if q = Nat.minFac N then (Nat.minFac N : ℝ) else 0)) := by
  have hmul :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (q : ℝ)) atTop (𝓝 (q : ℝ))).mul
      (tendsto_normalizedTerm hq)
  by_cases hqm : q = Nat.minFac N
  · subst q
    simpa using hmul
  · simpa [hqm] using hmul

/-- The normalized first moment converges to the unique ground-state value. -/
theorem normalizedFirstMoment_tendsto_minFac {N : ℕ} (hN : 1 < N) :
    Tendsto (normalizedFirstMoment N) atTop
      (𝓝 (Nat.minFac N : ℝ)) := by
  classical
  have hsum :
      Tendsto
        (fun s : ℝ =>
          ∑ q ∈ divisorSupport N, (q : ℝ) * normalizedTerm N q s)
        atTop
        (𝓝 (∑ q ∈ divisorSupport N,
          if q = Nat.minFac N then (Nat.minFac N : ℝ) else 0)) :=
    tendsto_finsetSum (divisorSupport N)
      (fun q hq => tendsto_normalizedFirstMomentTerm hq)
  simpa [normalizedFirstMoment, minFac_mem_divisorSupport hN] using hsum

/-- The Gibbs mean converges to the least divisor. -/
theorem gibbsMean_tendsto_minFac {N : ℕ} (hN : 1 < N) :
    Tendsto (gibbsMean N) atTop (𝓝 (Nat.minFac N : ℝ)) := by
  have hquot :
      Tendsto
        (fun s : ℝ =>
          normalizedFirstMoment N s / normalizedVariance N s)
        atTop (𝓝 ((Nat.minFac N : ℝ) / 1)) :=
    (normalizedFirstMoment_tendsto_minFac hN).div
      (normalizedVariance_tendsto_one hN) (by norm_num)
  have hevent :
      (fun s : ℝ =>
        normalizedFirstMoment N s / normalizedVariance N s) =ᶠ[atTop]
        gibbsMean N :=
    Filter.Eventually.of_forall fun s => (gibbsMean_eq_normalized hN s).symm
  simpa using hquot.congr' hevent

/-- Derivative of one divisor Laplace mode. -/
theorem laplaceMode_hasDerivAt (q : ℕ) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ => Real.exp (-(2 * u) * (q : ℝ)))
      ((-2 * (q : ℝ)) * Real.exp (-(2 * s) * (q : ℝ))) s := by
  convert! (((hasDerivAt_id s).const_mul (-2 * (q : ℝ))).exp) using 1 <;> ring

/-- The variance derivative is minus twice the first spectral moment. -/
theorem variance_hasDerivAt (N : ℕ) (s : ℝ) :
    HasDerivAt (variance N) (-2 * spectralMoment N s) s := by
  have hsum :
      HasDerivAt
        (fun u : ℝ =>
          ∑ q ∈ divisorSupport N,
            Real.exp (-(2 * u) * (q : ℝ)))
        (∑ q ∈ divisorSupport N,
          (-2 * (q : ℝ)) * Real.exp (-(2 * s) * (q : ℝ))) s := by
    apply HasDerivAt.fun_sum
    intro q hq
    exact laplaceMode_hasDerivAt q s
  have hfun :
      variance N =
        (fun u : ℝ =>
          ∑ q ∈ divisorSupport N,
            Real.exp (-(2 * u) * (q : ℝ))) := by
    funext u
    exact variance_eq_laplace N u
  rw [hfun]
  convert hsum using 1
  unfold spectralMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- The logarithmic derivative of the variance is minus twice the Gibbs mean. -/
theorem log_variance_hasDerivAt {N : ℕ} (hN : 1 < N) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ => Real.log (variance N u))
      (-2 * gibbsMean N s) s := by
  have hlog := (variance_hasDerivAt N s).log (variance_pos hN s).ne'
  unfold gibbsMean
  convert hlog using 1 <;> ring

/-- Minus one half of the logarithmic derivative of the GP variance. -/
def logarithmicSlope (N : ℕ) (s : ℝ) : ℝ :=
  -((1 : ℝ) / 2) * deriv (fun u : ℝ => Real.log (variance N u)) s

/-- Exact finite-parameter identity between logarithmic slope and Gibbs mean. -/
theorem logarithmicSlope_eq_gibbsMean {N : ℕ} (hN : 1 < N) (s : ℝ) :
    logarithmicSlope N s = gibbsMean N s := by
  unfold logarithmicSlope
  rw [(log_variance_hasDerivAt hN s).deriv]
  ring

/-- The logarithmic slope converges to the least divisor. -/
theorem logarithmicSlope_tendsto_minFac {N : ℕ} (hN : 1 < N) :
    Tendsto (logarithmicSlope N) atTop
      (𝓝 (Nat.minFac N : ℝ)) := by
  have hevent : logarithmicSlope N =ᶠ[atTop] gibbsMean N :=
    Filter.Eventually.of_forall fun s => logarithmicSlope_eq_gibbsMean hN s
  exact (gibbsMean_tendsto_minFac hN).congr' hevent.symm

/-- Gibbs-mean recovery interface. -/
def GibbsMeanRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (gibbsMean N) atTop (𝓝 (Nat.minFac N : ℝ))

/-- Logarithmic-slope recovery interface. -/
def LogarithmicSlopeRecoversMinFac (N : ℕ) : Prop :=
  Tendsto (logarithmicSlope N) atTop (𝓝 (Nat.minFac N : ℝ))

/-- The two equivalent first-moment coordinates. -/
def GibbsMinFacEncoding (N : ℕ) : Prop :=
  GibbsMeanRecoversMinFac N ∧ LogarithmicSlopeRecoversMinFac N

/-- Universal Gibbs/logarithmic-slope analytical closure. -/
theorem GIBBS_MINFAC_ENCODING {N : ℕ} (hN : 1 < N) :
    GibbsMinFacEncoding N :=
  ⟨gibbsMean_tendsto_minFac hN, logarithmicSlope_tendsto_minFac hN⟩

end Analytic
end MinFacGP
