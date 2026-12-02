import AHVRPrimeCoefficients
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Absolute convergence of logarithm-weighted prime-power moments. -/

noncomputable section

namespace AHVR.PrimeReconstruction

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
