import LanglandsAssembly.GrandRHTaylorEquivalence
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LanglandsAssembly
namespace GrandRHPrincipalZeta

open GrandRHArithmeticSkeleton GrandRHPrimeTail GrandRHCayleyGeometry
  GrandRHTaylorObstruction GrandRHPoleRegularization GrandRHTaylorEquivalence

/-!
# Concrete principal zeta data

Use Mathlib's actual Riemann zeta, von Mangoldt and Möbius functions.
Construct the ordinary absolute prime moment, actual logarithmic
derivative, strip reflection and genuine pole-cleared continuation.
The arithmetic cancellation estimate is NOT assumed or proved here.
This module is independent of the pending Euler–Taylor exchange.
-/

/-- Actual principal GL(1)/Q datum, not a freely chosen L-function.
The auxiliary Hardy smoothing order is set to one; no Hardy
membership claim is made by this choice. -/
def zetaData : AutomorphicData where
  Datum := Unit
  dual := id
  standardL := fun _ => riemannZeta
  coefficients := fun _ n => if n = 0 then 0 else 1
  inverseCoefficients := fun _ n => (ArithmeticFunction.moebius n : ℂ)
  vonMangoldt := fun _ n => (ArithmeticFunction.vonMangoldt n : ℂ)
  poleFactor := fun _ s => s - 1
  hardyOrder := fun _ => 1

theorem zeta_absolutePrimeMoment : AbsolutePrimeMomentSummability zetaData := by
  intro D
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hs : LSeriesSummable f (5 / 4 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hs' : Summable (LSeries.term f (5 / 4 : ℂ)) := hs
  have hn := hs'.norm
  refine hn.congr ?_
  intro n
  rw [LSeries.norm_term_eq]
  by_cases h2 : 2 ≤ n
  · have h0 : n ≠ 0 := by omega
    have hre : (5 / 4 : ℂ).re = (5 / 4 : ℝ) := by norm_num
    rw [if_neg h0, hre, absolutePrimeWeight, if_pos h2]
    rfl
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl <;>
      simp [absolutePrimeWeight, f]

/-- Ordinary Dirichlet-series logarithmic derivative, prior to the
Cayley chain rule and scalar Laguerre expansion. -/
theorem zeta_logDerivative_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (LSeries.term (zetaData.vonMangoldt ()) s)
      (-deriv riemannZeta s / riemannZeta s) := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have h : LSeriesSummable f s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hh : HasSum (LSeries.term f s) (LSeries f s) := h.LSeriesHasSum
  change HasSum (LSeries.term f s) (-deriv riemannZeta s / riemannZeta s)
  have he : LSeries f s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [← he]
  exact hh

theorem zeta_zeroReflection : ZeroReflection zetaData := by
  intro D ρ hρ
  obtain ⟨hlo, hhi, hz⟩ := hρ
  have hz' : riemannZeta ρ = 0 := hz
  have hn : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
    intro n he
    have hr := congrArg Complex.re he
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : ρ ≠ 1 := by
    intro he
    rw [he] at hhi
    norm_num at hhi
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · change riemannZeta (1 - ρ) = 0
    rw [riemannZeta_one_sub hn h1, hz', mul_zero]

/-- Forward geometry complementary to the compiled inverse map. -/
theorem primeCayley_re_gt_half_of_disk (w : ℂ) (hw : ‖w‖ < 1) :
    (1 : ℝ) / 2 < (primeCayley w).re := by
  have hn : 1 - w ≠ 0 := by
    intro he
    have he' : w = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hw
    exact (lt_irrefl (1 : ℝ)) hw
  have hp : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hn
  have hsq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hh := mul_pos (sub_pos.mpr hw) (show 0 < 1 + ‖w‖ by positivity)
    nlinarith
  have hgap : 2 * (1 - w.re) - Complex.normSq (1 - w) =
      1 - Complex.normSq w := by
    simp [Complex.normSq_apply] <;> ring
  have hratio : (1 : ℝ) / 2 < (1 - w.re) / Complex.normSq (1 - w) :=
    (lt_div_iff₀ hp).mpr (by linarith)
  have he : primeCayley w = -2 + 5 / (1 - w) := by
    unfold primeCayley
    field_simp [hn] <;> ring
  have hre : (primeCayley w).re =
      -2 + 5 * ((1 - w.re) / Complex.normSq (1 - w)) := by
    rw [he, Complex.add_re, Complex.div_re]
    simp <;> ring
  rw [hre]
  linarith

theorem primeCayley_analyticAt_of_disk (w : ℂ) (hw : ‖w‖ < 1) :
    AnalyticAt ℂ primeCayley w := by
  have hn : 1 - w ≠ 0 := by
    intro he
    have he' : w = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hw
    exact (lt_irrefl (1 : ℝ)) hw
  have hnum : AnalyticAt ℂ (fun z : ℂ => 5 * z) w := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := by fun_prop
  unfold primeCayley
  exact (analyticAt_const (v := (3 : ℂ))).add (hnum.div hden hn)

/-- Genuine regularization obtained from the entire completed-zeta
modification, not literal multiplication at the removed pole.
For Re(s)>0 it is holomorphic, and its value at s=1 is one. -/
def zetaPoleCleared (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

theorem zetaPoleCleared_one : zetaPoleCleared 1 = 1 := by
  simp [zetaPoleCleared]

theorem zetaPoleCleared_eq (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaPoleCleared s = (s - 1) * riemannZeta s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have he : (s - 1) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) =
      (s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1 := by
    field_simp [hs0, h1s, hs1'] <;> ring
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  unfold zetaPoleCleared
  rw [← he]
  ring

theorem zetaPoleCleared_analyticAt (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ zetaPoleCleared s := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    exact (lt_irrefl (0 : ℝ)) hs
  have hZ : AnalyticAt ℂ completedRiemannZeta₀ s :=
    differentiable_completedZeta₀.analyticAt s
  have hGamma : AnalyticAt ℂ (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.analyticAt s
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hinv : AnalyticAt ℂ (fun z : ℂ => 1 / z) s :=
    analyticAt_const.div analyticAt_id hs0
  have hnum : AnalyticAt ℂ
      (fun z : ℂ => (z - 1) * (completedRiemannZeta₀ z - 1 / z) + 1) s :=
    (hsub.mul (hZ.sub hinv)).add analyticAt_const
  have he : zetaPoleCleared =
      (fun z : ℂ => (z - 1) * (completedRiemannZeta₀ z - 1 / z) + 1) *
        (fun z : ℂ => (Complex.Gammaℝ z)⁻¹) := by
    funext z
    change ((z - 1) * (completedRiemannZeta₀ z - 1 / z) + 1) / Complex.Gammaℝ z =
      ((z - 1) * (completedRiemannZeta₀ z - 1 / z) + 1) * (Complex.Gammaℝ z)⁻¹
    exact div_eq_mul_inv _ _
  rw [he]
  exact hnum.mul hGamma

theorem zetaPoleCleared_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) :
    zetaPoleCleared s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaPoleCleared_one]
    norm_num
  have h0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  rw [zetaPoleCleared_eq s h0 h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

theorem primeCayley_eventually_one_lt_re :
    ∀ᶠ w in 𝓝 (0 : ℂ), 1 < (primeCayley w).re := by
  have hc : ContinuousAt primeCayley (0 : ℂ) :=
    (primeCayley_analyticAt_of_disk 0 (by norm_num)).continuousAt
  have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (primeCayley 0) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num [primeCayley])
  exact hc hmem

/-- The actual zeta pole-aware continuation, in the frozen Cayley
coordinate. No provider field is supplied by assuming RH. -/
def zetaContinuation : CayleyHolomorphicContinuation zetaData where
  regularized := fun _ w => zetaPoleCleared (primeCayley w)
  analytic := by
    intro D w hw
    have hn : ‖w‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hw
    exact (zetaPoleCleared_analyticAt (primeCayley w)
      (by linarith [primeCayley_re_gt_half_of_disk w hn])).comp
      (primeCayley_analyticAt_of_disk w hn)
  centerNonzero := by
    intro D
    apply zetaPoleCleared_ne_zero_of_one_le_re
    norm_num [primeCayley]
  centerGerm := by
    intro D
    filter_upwards [primeCayley_eventually_one_lt_re] with w hw
    have h0 : primeCayley w ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hw
      norm_num at hw
    have h1 : primeCayley w ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hw
      exact (lt_irrefl (1 : ℝ)) hw
    change zetaPoleCleared (primeCayley w) =
      (primeCayley w - 1) * riemannZeta (primeCayley w)
    exact zetaPoleCleared_eq _ h0 h1
  stripAgreement := by
    intro D w hw hr hl
    have h0 : primeCayley w ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hr
      norm_num at hr
    have h1 : primeCayley w ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hl
      exact (lt_irrefl (1 : ℝ)) hl
    change zetaPoleCleared (primeCayley w) =
      (primeCayley w - 1) * riemannZeta (primeCayley w)
    exact zetaPoleCleared_eq _ h0 h1

theorem zeta_poleLogDerivative_analyticAt (D : zetaData.Datum) :
    AnalyticAt ℂ (poleLogDerivative zetaData D) 0 := by
  have hC : AnalyticAt ℂ primeCayley 0 :=
    primeCayley_analyticAt_of_disk 0 (by norm_num)
  have hQ : AnalyticAt ℂ (fun w : ℂ => primeCayley w - 1) 0 :=
    hC.sub analyticAt_const
  have hQ0 : primeCayley 0 - 1 ≠ 0 := by norm_num [primeCayley]
  change AnalyticAt ℂ
    (fun w : ℂ => deriv (fun v : ℂ => primeCayley v - 1) w /
      (primeCayley w - 1)) 0
  exact hQ.deriv.div hQ hQ0

/-- Exact disk-zero readout for the actual zeta continuation. The
classical zero-free region Re(s)>=1 and the repaired value at one
exclude extraneous zeros; zeros in the open strip remain unrestricted. -/
theorem zeta_continuationDiskExactness :
    ContinuationDiskExactness zetaData zetaContinuation := by
  intro D w hw hz
  let s := primeCayley w
  have hr : (1 : ℝ) / 2 < s.re := primeCayley_re_gt_half_of_disk w hw
  change zetaPoleCleared s = 0 at hz
  have hl : s.re < 1 := by
    by_contra! h
    exact zetaPoleCleared_ne_zero_of_one_le_re s h hz
  have h0 : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hr
    norm_num at hr
  have h1 : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hl
    exact (lt_irrefl (1 : ℝ)) hl
  rw [zetaPoleCleared_eq s h0 h1] at hz
  have hZ : riemannZeta s = 0 :=
    (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨s, ⟨by linarith, hl, hZ⟩, hr, rfl⟩

/-- Genuine principal strip equivalence. The exponential tail still
requires its exact coefficient identity; the pending V8 module is
not imported here. The arithmetic bound is not asserted. -/
theorem ZETA_STRIP_RH_IFF_FINITE_PRIME_LAGUERRE
    (tail : ExponentialTail zetaData) :
    GRAND_RH zetaData ↔ FiniteArithmeticBound zetaData :=
  GRAND_RH_iff_finiteArithmeticBound_of_continuation zetaData
    zetaContinuation zeta_continuationDiskExactness zeta_zeroReflection tail

end GrandRHPrincipalZeta
end LanglandsAssembly
