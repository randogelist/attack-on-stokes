import AHVRPrimeTaylor
import Mathlib.NumberTheory.LSeries.Deriv

/-! The Taylor coefficients used for boundary reconstruction can be read directly
from absolutely convergent, logarithm-weighted prime-power sums at 2+it.
The correction includes the principal-character pole compensator. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

def eulerCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  completionCorrection χ s + (if q = 1 then 1 / (s - 1) else 0)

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

private theorem weighted_eq_iterate {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :
    logWeightedCoeff χ k = LSeries.logMul^[k] (twistCoeff χ) :=
  funext fun n => (logMul_iterate (twistCoeff χ) k n).symm

private theorem twist_abscissa_lt {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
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
  rw [weighted_eq_iterate]
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using twist_abscissa_lt χ hs)

theorem hasSum_primePowerMoment {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (logWeightedCoeff χ k) s) (primePowerMoment χ k s) :=
  (summable_norm_iff.mp (primePowerMoment_summable_norm χ k hs)).hasSum

private theorem response_eq_arithmetic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    characterResponse χ s = eulerCorrection χ s - LSeries (twistCoeff χ) s := by
  have hL : LSeries (twistCoeff χ) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [characterResponse_euler χ hp hs, eulerCorrection, hL, neg_div]
  abel

/-- Evaluation of every derivative of the Euler germ by prime powers on the
half-plane of absolute convergence. The only ordinary derivatives in the
answer are those of the explicit conductor, Gamma and pole correction. -/
theorem eulerGerm_iteratedDeriv_eq_primePowerMoment {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv k (eulerGermValue χ) s =
      iteratedDeriv k (eulerCorrection χ) s - (-1 : ℂ) ^ k * primePowerMoment χ k s := by
  have hab := twist_abscissa_lt χ hs
  have hL := LSeries_analyticOnNhd (twistCoeff χ) s hab
  have hcomp := (Character.completion_differentiable χ).analyticAt s
  have hResp : AnalyticAt ℂ (characterResponse χ) s :=
    hcomp.deriv.div hcomp (Character.completion_ne_zero_right χ (by linarith))
  have hopen : {z : ℂ | (1 : ℝ) < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hc : AnalyticAt ℂ (eulerCorrection χ) s := by
    apply (hResp.add hL).congr
    filter_upwards [hopen] with z hz
    change characterResponse χ z + LSeries (twistCoeff χ) z = eulerCorrection χ z
    rw [response_eq_arithmetic χ hp hz, sub_add_cancel]
  have hlocal : eulerGermValue χ =ᶠ[𝓝 s] (eulerCorrection χ - LSeries (twistCoeff χ)) := by
    filter_upwards [hopen] with z hz
    exact (eulerGermValue_eq_response χ hp hz).trans (response_eq_arithmetic χ hp hz)
  rw [hlocal.iteratedDeriv_eq k, iteratedDeriv_sub hc.contDiffAt hL.contDiffAt,
    LSeries_iteratedDeriv k hab, primePowerMoment, weighted_eq_iterate] <;> rfl

/-- The Taylor term expressed entirely in terms of the explicit correction
and one absolutely convergent prime-power moment at 2+it. -/
def primeMomentTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) (k : ℕ) : ℂ :=
  (chart a t - taylorCenter t) ^ k / (k.factorial : ℂ) *
    (iteratedDeriv k (eulerCorrection χ) (taylorCenter t) -
      (-1 : ℂ) ^ k * primePowerMoment χ k (taylorCenter t))

def primeMomentResponse {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) : ℂ :=
  ∑' k : ℕ, primeMomentTerm χ a t k

private theorem momentTerm_eq_taylorTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (a t : ℝ) : primeMomentTerm χ a t = taylorPrimeTerm χ a t := by
  funext k
  have hs : (1 : ℝ) < (taylorCenter t).re := by change (1 : ℝ) < 2; norm_num
  simp only [primeMomentTerm, taylorPrimeTerm, eulerGerm_iteratedDeriv_eq_primePowerMoment χ hp k hs]

theorem hasSum_primeMomentResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    HasSum (primeMomentTerm χ a t) (characterResponse χ (chart a t)) := by
  rw [momentTerm_eq_taylorTerm χ hp]
  exact hasSum_taylorPrimeResponse χ hp t ha ha'

theorem primeMomentResponse_eq_taylorResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (a t : ℝ) :
    primeMomentResponse χ a t = taylorPrimeResponse χ a t := by
  rw [primeMomentResponse, taylorPrimeResponse, momentTerm_eq_taylorTerm χ hp]

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

/-- The prime-power moment reconstruction uses absolute convergence at 2+it,
then Taylor summation, then weak convergence at the critical line. -/
theorem zeroCountingMeasure_from_primePowerMoments (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (primeMomentResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  simpa only [primeMomentResponse_eq_taylorResponse χ hp] using
    zeroCountingMeasure_from_taylorPrimePowers hAHVR χ hp f

/-- The principal specialization uses the existing xi witness. -/
theorem principal_zeroCountingMeasure_from_primePowerMoments (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
      atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) := by
  simpa only [primeMomentResponse_eq_taylorResponse _ DirichletCharacter.isPrimitive_one_level_one] using
    principal_zeroCountingMeasure_from_taylorPrimePowers f

end AHVR
