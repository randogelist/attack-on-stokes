import LanglandsAssembly.GrandRHLaguerreEnvelope
import LanglandsAssembly.GrandRHPoleRegularization

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace LanglandsAssembly
namespace GrandRHEulerTaylorExchange

open GrandRHArithmeticSkeleton GrandRHPrimeTail GrandRHLaguerreEnvelope
  GrandRHTaylorObstruction GrandRHPoleRegularization

/-!
# Absolute prime–Taylor exchange on a fixed small disk

The verified finite Laguerre majorant gives absolute double summability
from the ordinary prime moment at 5/4. The only remaining scalar identity
in this module is the universal Laguerre kernel generating formula.
The Euler logarithmic derivative is supplied as its ordinary local germ,
not as an assumed coefficient identity. Taylor uniqueness then gives
the registered PrimeLaguerreIdentity.
-/

/-- The global coefficient majorant, without the omitted-tail condition. -/
theorem fullPrimeTerm_norm_le_global (A : AutomorphicData)
    (D : A.Datum) (k n : ℕ) :
    ‖fullPrimeTerm A D k n‖ ≤
      ((5 / 4 : ℝ) * 5 ^ k) * absolutePrimeWeight A D n := by
  by_cases hn : 2 ≤ n
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hl := laguerreOne_abs_le_exp k (5 * Real.log (n : ℝ))
      (mul_nonneg (by norm_num) (Real.log_nonneg hn1))
    have he : Real.exp (5 * Real.log (n : ℝ) / 4) =
        (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hn0]
      congr 1
      ring
    rw [he] at hl
    have hp : (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) ≤
        (n : ℝ) ^ (3 : ℕ) := by
      calc
        _ = (n : ℝ) ^ ((5 / 4 : ℝ) + 5 / 4) := (Real.rpow_add hn0 _ _).symm
        _ ≤ (n : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = _ := Real.rpow_natCast (n : ℝ) 3
    have hratio : (n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤
        1 / (n : ℝ) ^ (5 / 4 : ℝ) :=
      (div_le_div_iff₀ (pow_pos hn0 _) (Real.rpow_pos_of_pos hn0 _)).2
        (by simpa only [one_mul] using hp)
    rw [fullPrimeTerm, if_pos hn, absolutePrimeWeight, if_pos hn]
    change ‖primeLaguerreTerm A D k n‖ ≤
      ((5 / 4 : ℝ) * 5 ^ k) * (‖A.vonMangoldt D n‖ / (n : ℝ) ^ (5 / 4 : ℝ))
    unfold primeLaguerreTerm
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      _ ≤ ‖A.vonMangoldt D n‖ / (n : ℝ) ^ (3 : ℕ) *
          ((5 / 4 : ℝ) * 5 ^ k * (n : ℝ) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ((5 / 4 : ℝ) * 5 ^ k * ‖A.vonMangoldt D n‖) *
          ((n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ) ^ (3 : ℕ)) := by ring
      _ ≤ ((5 / 4 : ℝ) * 5 ^ k * ‖A.vonMangoldt D n‖) *
          (1 / (n : ℝ) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  · simp [fullPrimeTerm, absolutePrimeWeight, hn]

theorem fullPrimeTerm_summable (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A) (D : A.Datum) (k : ℕ) :
    Summable (fullPrimeTerm A D k) :=
  ((P D).mul_left ((5 / 4 : ℝ) * 5 ^ k)).of_norm_bounded
    (fullPrimeTerm_norm_le_global A D k)

private theorem summable_product_weight (u v : ℕ → ℝ)
    (hu : Summable u) (hv : Summable v)
    (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ k, 0 ≤ v k) :
    Summable (fun p : ℕ × ℕ => u p.1 * v p.2) := by
  apply (summable_prod_of_nonneg
    (f := fun p : ℕ × ℕ => u p.1 * v p.2)
    (fun p => mul_nonneg (hu0 p.1) (hv0 p.2))).2
  refine ⟨fun n => hv.mul_left (u n), ?_⟩
  have he : (fun n => ∑' k : ℕ, u n * v k) =
      fun n => u n * ∑' k : ℕ, v k := by
    funext n
    exact hv.tsum_mul_left (u n)
  rw [he]
  exact hu.mul_right _

/-- Absolute double summability on the disk of radius 1/5. -/
theorem primeLaguerreDouble_summable (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A) (D : A.Datum)
    (w : ℂ) (hw : ‖w‖ < 1 / 5) :
    Summable (Function.uncurry (fun n k => fullPrimeTerm A D k n * w ^ k)) := by
  let u : ℕ → ℝ := fun n => (5 / 4 : ℝ) * absolutePrimeWeight A D n
  let v : ℕ → ℝ := fun k => (5 * ‖w‖) ^ k
  have hu : Summable u := (P D).mul_left _
  have hv : Summable v := summable_geometric_of_lt_one (by positivity) (by linarith)
  have hu0 : ∀ n, 0 ≤ u n := fun n =>
    mul_nonneg (by norm_num) (absolutePrimeWeight_nonneg A D n)
  have hv0 : ∀ k, 0 ≤ v k := fun k => pow_nonneg (by positivity) k
  apply (summable_product_weight u v hu hv hu0 hv0).of_norm_bounded
  rintro ⟨n,k⟩
  change ‖fullPrimeTerm A D k n * w ^ k‖ ≤
    ((5 / 4 : ℝ) * absolutePrimeWeight A D n) * (5 * ‖w‖) ^ k
  rw [norm_mul, norm_pow]
  calc
    _ ≤ (((5 / 4 : ℝ) * 5 ^ k) * absolutePrimeWeight A D n) * ‖w‖ ^ k :=
      mul_le_mul_of_nonneg_right (fullPrimeTerm_norm_le_global A D k n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Universal scalar Laguerre generating function. Its separate
formal proof remains to be supplied; no automorphic cancellation
is present in this identity. -/
def laguerreKernel (x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * w / (1 - w)) / (1 - w) ^ 2

def ScalarLaguerreExpansion : Prop :=
  ∀ (x : ℝ), 0 ≤ x → ∀ w : ℂ, ‖w‖ < 1 / 5 →
    HasSum (fun k : ℕ => (laguerreOne k x : ℂ) * w ^ k) (laguerreKernel x w)

def primeCayleySummand (A : AutomorphicData) (D : A.Datum)
    (n : ℕ) (w : ℂ) : ℂ :=
  if 2 ≤ n then
    A.vonMangoldt D n / (n : ℂ) ^ 3 * laguerreKernel (5 * Real.log (n : ℝ)) w
  else 0

/-- Ordinary local Euler logarithmic-derivative germ in Cayley
coordinates. The normalization is exactly s'(w)/5=(1-w)^(-2). -/
def EulerCayleyGerm (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, ∀ᶠ w in 𝓝 (0 : ℂ),
    HasSum (fun n : ℕ => primeCayleySummand A D n w)
      ((poleLogDerivative A D w - cayleyLogDerivative A D w) / 5)

theorem primeCayleySummand_hasSum (A : AutomorphicData) (D : A.Datum)
    (S : ScalarLaguerreExpansion) (n : ℕ) (w : ℂ) (hw : ‖w‖ < 1 / 5) :
    HasSum (fun k : ℕ => fullPrimeTerm A D k n * w ^ k)
      (primeCayleySummand A D n w) := by
  by_cases hn : 2 ≤ n
  · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hs := (S (5 * Real.log (n : ℝ))
      (mul_nonneg (by norm_num) (Real.log_nonneg hn1)) w hw).mul_left
        (A.vonMangoldt D n / (n : ℂ) ^ 3)
    simpa only [fullPrimeTerm, primeLaguerreTerm, primeCayleySummand,
      if_pos hn, mul_assoc] using hs
  · simp [fullPrimeTerm, primeCayleySummand, hn]

def primeLaguerreCoefficient (A : AutomorphicData) (D : A.Datum) (k : ℕ) : ℂ :=
  ∑' n : ℕ, fullPrimeTerm A D k n

/-- Exchange the prime and Taylor sums using the actual double
summability proof, not an external interchange hypothesis. -/
theorem primeLaguerreCoefficient_hasSum (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A) (D : A.Datum)
    (S : ScalarLaguerreExpansion) (w y : ℂ) (hw : ‖w‖ < 1 / 5)
    (h : HasSum (fun n : ℕ => primeCayleySummand A D n w) y) :
    HasSum (fun k : ℕ => primeLaguerreCoefficient A D k * w ^ k) y := by
  let f : ℕ → ℕ → ℂ := fun n k => fullPrimeTerm A D k n * w ^ k
  have hs : Summable (Function.uncurry f) :=
    primeLaguerreDouble_summable A P D w hw
  have hcol : Summable (fun k : ℕ => ∑' n : ℕ, f n k) :=
    hs.prod_symm.prod
  have hy : (∑' k : ℕ, ∑' n : ℕ, f n k) = y := by
    calc
      _ = ∑' n : ℕ, ∑' k : ℕ, f n k := hs.tsum_comm
      _ = ∑' n : ℕ, primeCayleySummand A D n w :=
        tsum_congr fun n => (primeCayleySummand_hasSum A D S n w hw).tsum_eq
      _ = y := h.tsum_eq
  have he : (fun k : ℕ => ∑' n : ℕ, f n k) =
      fun k => primeLaguerreCoefficient A D k * w ^ k := by
    funext k
    exact (fullPrimeTerm_summable A P D k).tsum_mul_right (w ^ k)
  have hh := hcol.hasSum
  rw [hy, he] at hh
  exact hh

/-- The regularized logarithmic derivative germ is analytic even
when the literal product has an incorrect value at a removed pole. -/
theorem cayleyLogDerivative_analyticAt_of_continuation
    (A : AutomorphicData) (P : CayleyHolomorphicContinuation A)
    (D : A.Datum) : AnalyticAt ℂ (cayleyLogDerivative A D) 0 := by
  have ha := P.analytic D 0 (Metric.mem_ball_self (by norm_num))
  have hg : AnalyticAt ℂ (fun w : ℂ =>
      deriv (P.regularized D) w / P.regularized D w) 0 :=
    ha.deriv.div ha (P.centerNonzero D)
  apply hg.congr
  filter_upwards [(P.centerGerm D).deriv, P.centerGerm D] with w hd hv
  change deriv (P.regularized D) w = deriv (cayleyRegularized A D) w at hd
  change P.regularized D w = cayleyRegularized A D w at hv
  change deriv (P.regularized D) w / P.regularized D w =
    deriv (cayleyRegularized A D) w / cayleyRegularized A D w
  rw [hd, hv]

/-- Taylor uniqueness derives the registered exact prime coefficient
identity from the ordinary Euler germ, the universal scalar generating
formula and the already established absolute prime majorant. -/
theorem primeLaguerreIdentity_of_eulerGerm (A : AutomorphicData)
    (P : AbsolutePrimeMomentSummability A)
    (C : CayleyHolomorphicContinuation A)
    (poleAnalytic : ∀ D : A.Datum, AnalyticAt ℂ (poleLogDerivative A D) 0)
    (S : ScalarLaguerreExpansion) (E : EulerCayleyGerm A) :
    PrimeLaguerreIdentity A := by
  intro D k
  let G : ℂ → ℂ := fun w =>
    (poleLogDerivative A D w - cayleyLogDerivative A D w) / 5
  let c : ℕ → ℂ := fun j =>
    (poleTaylorCoefficient A D j - taylorCoefficient A D j) / 5
  have hp : HasFPowerSeriesAt G
      (FormalMultilinearSeries.ofScalars ℂ (primeLaguerreCoefficient A D)) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [E D, Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 5)]
      with w hw hball
    have hn : ‖w‖ < 1 / 5 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hball
    have hsum := primeLaguerreCoefficient_hasSum A P D S w (G w) hn hw
    simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using hsum
  have hP : HasFPowerSeriesAt (poleLogDerivative A D)
      (FormalMultilinearSeries.ofScalars ℂ (poleTaylorCoefficient A D)) 0 :=
    (poleAnalytic D).hasFPowerSeriesAt
  have hC : HasFPowerSeriesAt (cayleyLogDerivative A D)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoefficient A D)) 0 :=
    (cayleyLogDerivative_analyticAt_of_continuation A C D).hasFPowerSeriesAt
  have hactual : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [hasFPowerSeriesAt_iff'.mp hP, hasFPowerSeriesAt_iff'.mp hC]
      with w ha hb
    simp only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at ha hb ⊢
    have hs := (ha.sub hb).div_const (5 : ℂ)
    have he : (fun j : ℕ =>
        (w ^ j * poleTaylorCoefficient A D j - w ^ j * taylorCoefficient A D j) / 5) =
        fun j => w ^ j * c j := by
      funext j
      dsimp [c]
      ring
    change HasSum (fun j : ℕ =>
        (w ^ j * poleTaylorCoefficient A D j - w ^ j * taylorCoefficient A D j) / 5)
      (G w) at hs
    rw [he] at hs
    exact hs
  have he := hp.eq_formalMultilinearSeries hactual
  have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff k) he
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hk
  change HasSum (fullPrimeTerm A D k) (c k)
  rw [← hk]
  exact (fullPrimeTerm_summable A P D k).hasSum

end GrandRHEulerTaylorExchange
end LanglandsAssembly
