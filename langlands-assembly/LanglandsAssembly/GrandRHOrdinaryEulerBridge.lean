import LanglandsAssembly.GrandRHPrincipalZeta
import LanglandsAssembly.GrandRHLaguerreGenerating

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace LanglandsAssembly
namespace GrandRHOrdinaryEulerBridge

open GrandRHArithmeticSkeleton GrandRHPrimeTail GrandRHEulerTaylorExchange
  GrandRHLaguerreGenerating GrandRHPrincipalZeta GrandRHPoleRegularization
  GrandRHNativeAnalyticClosure GrandRHNativeCircle GrandRHNativeAAUR

/-!
# Ordinary Euler logarithmic derivative to the exact Cayley germ

The universal scalar normalization and chain rule are independent of
RH. The actual Dirichlet series, including its ordinary convergence
and logarithmic-derivative identity, is the input. The principal
specialization uses Mathlib's zeta and von Mangoldt functions.
This candidate does not change the frozen arithmetic statistic.
-/

theorem primeCayley_hasDerivAt (w : ℂ) (hne : 1 - w ≠ 0) :
    HasDerivAt primeCayley (5 / (1 - w) ^ 2) w := by
  have ha : HasDerivAt (fun z : ℂ => 5 * z) 5 w :=
    hasDerivAt_const_mul (x := w) 5
  have hb : HasDerivAt (fun z : ℂ => 1 - z) (-1) w :=
    (hasDerivAt_id' w).const_sub 1
  have hc := (ha.div hb hne).const_add (3 : ℂ)
  have he : ((5 : ℂ) * (1 - w) - (5 * w) * (-1)) / (1 - w) ^ 2 =
      5 / (1 - w) ^ 2 := by
    congr 1
    ring
  rw [he] at hc
  exact hc

/-- The factor 5 cancels the derivative of the Cayley coordinate.
This identity is needed only in the ordinary Euler half-plane. -/
theorem cayley_logDerivative_difference (A : AutomorphicData)
    (D : A.Datum) (w : ℂ) (hne : 1 - w ≠ 0)
    (hQ : DifferentiableAt ℂ (A.poleFactor D) (primeCayley w))
    (hL : DifferentiableAt ℂ (A.standardL D) (primeCayley w))
    (hQ0 : A.poleFactor D (primeCayley w) ≠ 0)
    (hL0 : A.standardL D (primeCayley w) ≠ 0) :
    (poleLogDerivative A D w - cayleyLogDerivative A D w) / 5 =
      (-deriv (A.standardL D) (primeCayley w) /
        A.standardL D (primeCayley w)) / (1 - w) ^ 2 := by
  have hC := primeCayley_hasDerivAt w hne
  have hQa : HasDerivAt (fun v : ℂ => A.poleFactor D (primeCayley v))
      (deriv (A.poleFactor D) (primeCayley w) * (5 / (1 - w) ^ 2)) w :=
    hQ.hasDerivAt.comp w hC
  have hLa : HasDerivAt (fun v : ℂ => A.standardL D (primeCayley v))
      (deriv (A.standardL D) (primeCayley w) * (5 / (1 - w) ^ 2)) w :=
    hL.hasDerivAt.comp w hC
  have hFa : HasDerivAt (fun v : ℂ => regularizedL A D (primeCayley v))
      ((deriv (A.poleFactor D) (primeCayley w) * (5 / (1 - w) ^ 2)) *
        A.standardL D (primeCayley w) + A.poleFactor D (primeCayley w) *
        (deriv (A.standardL D) (primeCayley w) * (5 / (1 - w) ^ 2))) w :=
    hQa.mul hLa
  unfold poleLogDerivative cayleyLogDerivative
  rw [hQa.deriv, hFa.deriv]
  unfold regularizedL
  field_simp [hQ0, hL0, hne] <;> ring

/-- Positive-integer Dirichlet powers use precisely the exponential
kernel of the registered Laguerre generating formula. -/
theorem primeCayleySummand_eq_scaled_term (A : AutomorphicData)
    (D : A.Datum) (h1 : A.vonMangoldt D 1 = 0)
    (n : ℕ) (w : ℂ) :
    primeCayleySummand A D n w =
      LSeries.term (A.vonMangoldt D) (primeCayley w) n / (1 - w) ^ 2 := by
  by_cases hn : 2 ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    let u : ℂ := 5 * w / (1 - w)
    have hpow : (n : ℂ) ^ primeCayley w =
        (n : ℂ) ^ (3 : ℕ) * Complex.exp (Complex.log (n : ℂ) * u) := by
      change (n : ℂ) ^ ((3 : ℂ) + u) = _
      rw [Complex.cpow_add _ _ hc, Complex.cpow_def_of_ne_zero hc u]
      have h3 : (n : ℂ) ^ (3 : ℂ) = (n : ℂ) ^ (3 : ℕ) :=
        Complex.cpow_natCast (n : ℂ) 3
      rw [h3]
    have hexp : Complex.exp (-((5 * Real.log (n : ℝ) : ℝ) : ℂ) * w / (1 - w)) =
        (Complex.exp (Complex.log (n : ℂ) * u))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      rw [Complex.natCast_log]
      dsimp [u]
      ring
    rw [primeCayleySummand, if_pos hn, laguerreKernel, hexp,
      LSeries.term_of_ne_zero hn0, hpow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · have hs : n = 0 ∨ n = 1 := by omega
    rcases hs with rfl | rfl
    · simp [primeCayleySummand]
    · simp [primeCayleySummand, LSeries.term_def, h1]

/-- Ordinary right-half-plane data sufficient to construct the
previous EulerCayleyGerm. No global cancellation bound is present. -/
theorem eulerCayleyGerm_of_ordinaryEuler (A : AutomorphicData)
    (h1 : ∀ D : A.Datum, A.vonMangoldt D 1 = 0)
    (hQ : ∀ (D : A.Datum) (s : ℂ), 1 < s.re →
      DifferentiableAt ℂ (A.poleFactor D) s)
    (hL : ∀ (D : A.Datum) (s : ℂ), 1 < s.re →
      DifferentiableAt ℂ (A.standardL D) s)
    (hQ0 : ∀ (D : A.Datum) (s : ℂ), 1 < s.re → A.poleFactor D s ≠ 0)
    (hL0 : ∀ (D : A.Datum) (s : ℂ), 1 < s.re → A.standardL D s ≠ 0)
    (E : ∀ (D : A.Datum) (s : ℂ), 1 < s.re →
      HasSum (LSeries.term (A.vonMangoldt D) s)
        (-deriv (A.standardL D) s / A.standardL D s)) :
    EulerCayleyGerm A := by
  intro D
  filter_upwards [primeCayley_eventually_one_lt_re,
    Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw hb
  have hn : ‖w‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hb
  have hne : 1 - w ≠ 0 := by
    intro he
    have he' : w = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hn
    exact (lt_irrefl (1 : ℝ)) hn
  have h := (E D (primeCayley w) hw).div_const ((1 - w) ^ (2 : ℕ))
  have he : (fun n : ℕ =>
      LSeries.term (A.vonMangoldt D) (primeCayley w) n / (1 - w) ^ 2) =
      fun n => primeCayleySummand A D n w := by
    funext n
    exact (primeCayleySummand_eq_scaled_term A D (h1 D) n w).symm
  rw [he] at h
  rw [cayley_logDerivative_difference A D w hne
    (hQ D _ hw) (hL D _ hw) (hQ0 D _ hw) (hL0 D _ hw)]
  exact h

theorem zeta_eulerCayleyGerm : EulerCayleyGerm zetaData := by
  apply eulerCayleyGerm_of_ordinaryEuler
  · intro D
    simp [zetaData]
  · intro D s hs
    change DifferentiableAt ℂ (fun z : ℂ => z - 1) s
    fun_prop
  · intro D s hs
    have hne : s ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hs
      exact (lt_irrefl (1 : ℝ)) hs
    exact differentiableAt_riemannZeta hne
  · intro D s hs
    change s - 1 ≠ 0
    apply sub_ne_zero.mpr
    intro he
    rw [he, Complex.one_re] at hs
    exact (lt_irrefl (1 : ℝ)) hs
  · intro D s hs
    exact riemannZeta_ne_zero_of_one_le_re hs.le
  · intro D s hs
    cases D
    exact zeta_logDerivative_hasSum s hs

/-- Actual principal prime-Cayley inputs, with no external Taylor
identity, tail, or logarithmic-derivative germ premise. -/
def zeta_nativeContinuationInputs : PrimeCayleyContinuationInputs zetaData :=
  continuationInputs_of_eulerGerm zetaData zeta_absolutePrimeMoment
    zetaContinuation zeta_poleLogDerivative_analyticAt zeta_eulerCayleyGerm

theorem zeta_primeLaguerreIdentity : PrimeLaguerreIdentity zetaData :=
  zeta_nativeContinuationInputs.primeIdentity

theorem zeta_exponentialTail : ExponentialTail zetaData :=
  zeta_nativeContinuationInputs.exponentialTail

/-- Concrete strip-RH equivalence; the right hand side is not asserted.
This is the actual Mathlib zeta function with the actual arithmetic
coefficients, not an abstract family with an assumed analytic provider. -/
theorem ZETA_STRIP_RH_IFF_FINITE_PRIME_LAGUERRE_NATIVE :
    GRAND_RH zetaData ↔ FiniteArithmeticBound zetaData :=
  ZETA_STRIP_RH_IFF_FINITE_PRIME_LAGUERRE zeta_exponentialTail

theorem ZETA_STRIP_RH_IFF_WEIGHTED_L2 :
    GRAND_RH zetaData ↔ WeightedL2 (finitePrimeLaguerre zetaData ()) := by
  rw [ZETA_STRIP_RH_IFF_FINITE_PRIME_LAGUERRE_NATIVE]
  constructor
  · intro h
    exact (weightedL2_iff_subexponential _).mpr (h ())
  · intro h D
    cases D
    exact (weightedL2_iff_subexponential _).mp h

theorem ZETA_STRIP_RH_IFF_AAUR :
    GRAND_RH zetaData ↔ AAUR (finitePrimeLaguerre zetaData ()) :=
  ZETA_STRIP_RH_IFF_WEIGHTED_L2.trans (aaur_iff_weightedL2 _).symm

end GrandRHOrdinaryEulerBridge
end LanglandsAssembly
