import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Finite arithmetic approximants for the horizontal logarithmic derivative.
The limit at a fixed point of the absolute-convergence half-plane follows directly
from the twisted von Mangoldt Dirichlet series. The moving-point reconstruction
uses a separate estimate near the critical line. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace AHVR.PrimeReconstruction

def width (X : ℕ) : ℝ := (Real.sqrt (Real.log (X : ℝ)))⁻¹

theorem width_pos {X : ℕ} (hX : 2 ≤ X) : 0 < width X := by
  have hx : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  exact inv_pos.mpr (Real.sqrt_pos.2 (Real.log_pos hx))

theorem width_eventually_pos : ∀ᶠ X : ℕ in atTop, 0 < width X :=
  (eventually_ge_atTop (2 : ℕ)).mono fun _ hX => width_pos hX

theorem width_tendsto_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

def responsePoint (X : ℕ) (t : ℝ) : ℂ := ⟨1 / 2 + width X, t⟩

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem twistCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistCoeff χ 0 = 0 := by simp [twistCoeff]

theorem twistCoeff_eq_zero_of_not_isPrimePow {q n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : ¬ IsPrimePow n) : twistCoeff χ n = 0 := by
  simp [twistCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

/-- For a primitive character of modulus q the pole indicator is exactly q = 1.
Writing the subtraction as an interval integral includes s = 1. -/
def correctedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  primeSum χ X s - (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s)) else 0)

def completionCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  exact (if q = 1 then s⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
    Complex.digamma ((s + parity) / 2) / 2

def approxResponse {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (completionCorrection χ (responsePoint X t) -
    correctedPrimeSum χ X (responsePoint X t)).re

private theorem primeSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Measurable (primeSum χ X) := by
  unfold primeSum
  apply Finset.measurable_sum
  intro n _
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using (measurable_const : Measurable (fun _ : ℂ => (0 : ℂ)))
  · simp only [LSeries.term_of_ne_zero hn]
    exact measurable_const.div (measurable_const.pow measurable_id)

private theorem primeIntegral_measurable (X : ℕ) :
    Measurable (fun z : ℂ => ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-z)) := by
  have hf : Measurable (fun p : ℂ × ℝ => (p.2 : ℂ) ^ (-p.1)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_snd).pow measurable_fst.neg
  have h (a b : ℝ) : Measurable (fun z : ℂ => ∫ u in Set.Ioc a b, (u : ℂ) ^ (-z)) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc a b)) hf.stronglyMeasurable).measurable
  exact (h 1 X).sub (h X 1)

private theorem correctedPrimeSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Measurable (correctedPrimeSum χ X) := by
  change Measurable (fun z : ℂ => primeSum χ X z -
    (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-z)) else 0))
  by_cases hq : q = 1
  · simpa only [if_pos hq, Pi.sub_def] using
      (primeSum_measurable χ X).sub (primeIntegral_measurable X)
  · simpa only [if_neg hq, sub_zero] using primeSum_measurable χ X

private theorem completionCorrection_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (completionCorrection χ) := by
  classical
  have hinv : Measurable (fun s : ℂ => ((Complex.Gamma s)⁻¹)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.measurable.inv
  have hGamma : Measurable Complex.Gamma := by simpa only [inv_inv] using hinv
  have hd : Measurable Complex.digamma := by
    change Measurable (fun s : ℂ => deriv Complex.Gamma s / Complex.Gamma s)
    exact (measurable_deriv Complex.Gamma).div hGamma
  let κ : ℂ := if χ.Even then 0 else 1
  have harg : Measurable (fun z : ℂ => (z + κ) / 2) := by fun_prop
  have hp : Measurable (fun z : ℂ => if q = 1 then z⁻¹ else 0) := by
    by_cases hq : q = 1
    · simpa only [if_pos hq] using (measurable_inv : Measurable (fun z : ℂ => z⁻¹))
    · simpa only [if_neg hq] using (measurable_const : Measurable (fun _ : ℂ => (0 : ℂ)))
  change Measurable (fun z : ℂ => (if q = 1 then z⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 + Complex.digamma ((z + κ) / 2) / 2)
  exact (hp.add measurable_const).add ((hd.comp harg).div measurable_const)

theorem approxResponse_aestronglyMeasurable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) : AEStronglyMeasurable (approxResponse χ X) (volume : Measure ℝ) := by
  have hs : Measurable (responsePoint X) := by
    change Measurable (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
    simp only [responsePoint, Complex.mk_eq_add_mul_I]
    exact measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const)
  exact (Complex.continuous_re.measurable.comp
    (((completionCorrection_measurable χ).comp hs).sub
      ((correctedPrimeSum_measurable χ X).comp hs))).aestronglyMeasurable

/-- Exact finite Abel summation for the prime-power approximant. -/
theorem primeSum_by_parts {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) :
    primeSum χ X s =
      (X : ℂ) ^ (-s) * (∑ n ∈ Finset.range (X + 1), twistCoeff χ n) -
      ∑ k ∈ Finset.range X,
        (((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) *
          (∑ n ∈ Finset.range (k + 1), twistCoeff χ n) := by
  have hterm (n : ℕ) :
      LSeries.term (twistCoeff χ) s n = (n : ℂ) ^ (-s) * twistCoeff χ n := by
    rw [LSeries.term_def₀ (twistCoeff_zero χ), mul_comm]
  have hsub : X + 1 - 1 = X := by omega
  simp only [primeSum, hterm]
  simpa only [hsub, smul_eq_mul] using
    (Finset.sum_range_by_parts (fun n : ℕ => (n : ℂ) ^ (-s)) (twistCoeff χ) (X + 1))

/-- The uncentered prime-power cutoffs recover the negative logarithmic
derivative of the uncompleted L-function on the Euler-product half-plane. -/
theorem primeSum_tendsto_neg_logDerivative {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X : ℕ => primeSum χ X s) atTop
      (𝓝 (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)) := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  have hsum : HasSum (LSeries.term (twistCoeff χ) s) (LSeries (twistCoeff χ) s) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- In the Euler half-plane, the term subtracted from the principal character
converges to the logarithmic-derivative pole. -/
theorem primeIntegral_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X : ℕ => ∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s))
      atTop (𝓝 (1 / (s - 1))) := by
  have hneg : (-s).re < -1 := by simpa only [Complex.neg_re] using neg_lt_neg hs
  have heval : (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt hneg zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  rw [← heval]
  exact intervalIntegral_tendsto_integral_Ioi _ (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one)
    tendsto_natCast_atTop_atTop

/-- Initial identification on the open half-plane of the Euler product,
including the primitive principal branch. -/
theorem correctedPrimeSum_tendsto_right {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X : ℕ => correctedPrimeSum χ X s) atTop
      (𝓝 (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
        (if q = 1 then 1 / (s - 1) else 0))) := by
  have h := primeSum_tendsto_neg_logDerivative χ hs
  by_cases hq : q = 1
  · simpa only [correctedPrimeSum, if_pos hq] using h.sub (primeIntegral_tendsto hs)
  · simpa only [correctedPrimeSum, if_neg hq, sub_zero] using h

def logWeightedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (k n : ℕ) : ℂ :=
  Complex.log (n : ℂ) ^ k * twistCoeff χ n

theorem logWeightedCoeff_eq_zero_of_not_isPrimePow {q n : ℕ}
    (χ : DirichletCharacter ℂ q) (k : ℕ) (hn : ¬ IsPrimePow n) :
    logWeightedCoeff χ k n = 0 := by
  rw [logWeightedCoeff, twistCoeff_eq_zero_of_not_isPrimePow χ hn, mul_zero]

/-- This is the sum of χ(n)Λ(n)(log n)^k n^(-s) with the standard
L-series convention that its term at zero vanishes. -/
def primePowerMoment {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, LSeries.term (logWeightedCoeff χ k) s n

private theorem logMul_iterate (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = Complex.log (n : ℂ) ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Complex.log (n : ℂ) * (LSeries.logMul^[k] a) n = _
    rw [ih, pow_succ]
    ring

theorem logWeightedCoeff_eq_iterate_logMul {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :
    logWeightedCoeff χ k = LSeries.logMul^[k] (twistCoeff χ) :=
  funext fun n => (logMul_iterate (twistCoeff χ) k n).symm

theorem twistCoeff_abscissaOfAbsConv_lt {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (twistCoeff χ) < s.re := by
  have h : LSeries.abscissaOfAbsConv (twistCoeff χ) ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (y : ℂ)) hy
  exact h.trans_lt (by exact_mod_cast hs)

/-- Each arithmetic moment converges absolutely before the Taylor expansion
and the boundary limit are taken. -/
theorem primePowerMoment_summable_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖LSeries.term (logWeightedCoeff χ k) s n‖) := by
  apply summable_norm_iff.mpr
  change LSeriesSummable (logWeightedCoeff χ k) s
  rw [logWeightedCoeff_eq_iterate_logMul]
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using twistCoeff_abscissaOfAbsConv_lt χ hs)

theorem hasSum_primePowerMoment {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (logWeightedCoeff χ k) s) (primePowerMoment χ k s) :=
  (summable_norm_iff.mp (primePowerMoment_summable_norm χ k hs)).hasSum

end AHVR.PrimeReconstruction
