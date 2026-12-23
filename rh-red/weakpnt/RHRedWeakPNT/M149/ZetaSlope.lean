import RHRedWeakPNT.M149.ZeroFormula
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The primitive logarithmic derivative at level two.
Ten terms of the nonnegative von Mangoldt series already exceed one half. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace GPArithmetic.M149
noncomputable section

open Finset DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt

private theorem zetaOfConductorOne {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hd : d = 1) : LFunction χ = riemannZeta := by
  subst d
  exact LFunction_modOne_eq

private theorem primitiveSlope_two :
    primitiveSlope 2 = (deriv riemannZeta 2 / riemannZeta 2).re := by
  classical
  have hc : Fintype.card (DirichletCharacter ℂ 2) = 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_two]
  let χ := (1 : DirichletCharacter ℂ 2)
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hz : LFunction χ.primitiveCharacter = riemannZeta :=
    zetaOfConductorOne χ.primitiveCharacter DirichletCharacter.conductor_one
  unfold primitiveSlope
  rw [univ_eq_singleton_of_card_one χ hc, Finset.sum_singleton]
  change (deriv (LFunction χ.primitiveCharacter) 2 / LFunction χ.primitiveCharacter 2).re = _
  rw [hz]

private theorem zetaSlopeSeries :
    HasSum (fun n : ℕ => Λ n / (n : ℝ)^2) (-(deriv riemannZeta 2 / riemannZeta 2).re) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at h
  unfold LSeriesHasSum at h
  simpa only [LSeries.term_of_ne_zero' (show (2 : ℂ) ≠ 0 by norm_num), Complex.cpow_two,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.neg_re] using Complex.hasSum_re h

private theorem fifthPowerLogBound (p a : ℕ) (h : (2 : ℝ)^a ≤ (p : ℝ)^5) :
    (a : ℝ) * Real.log 2 ≤ 5 * Real.log p := by
  have u := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at u
  norm_num at u
  exact u

private theorem tenTerms :
    (0.5 : ℝ) ≤ ∑ n ∈ ({2,3,4,5,7,8,9,11,13,16} : Finset ℕ), Λ n / (n : ℝ)^2 := by
  have v4 : Λ 4 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 2) (by decide)
  have v8 : Λ 8 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 3) (by decide)
  have v9 : Λ 9 = Λ 3 := ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 2) (by decide)
  have v16 : Λ 16 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 4) (by decide)
  have l5 := fifthPowerLogBound 5 11 (by norm_num)
  have l7 := fifthPowerLogBound 7 14 (by norm_num)
  have l11 := fifthPowerLogBound 11 17 (by norm_num)
  have l13 := fifthPowerLogBound 13 18 (by norm_num)
  norm_num at l5 l7 l11 l13
  norm_num [Finset.sum_insert, v4, v8, v9, v16,
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 2 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 3 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 5 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 7 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 11 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 13 by decide)]
  linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9, l5, l7, l11, l13]

/-- At modulus two, the unique primitive L-function is the Riemann zeta function. -/
theorem zetaSlope : primitiveSlope 2 ≤ -0.5 := by
  rw [primitiveSlope_two]
  have h : (0.5 : ℝ) ≤ -(deriv riemannZeta 2 / riemannZeta 2).re :=
    tenTerms.trans (sum_le_hasSum _ (fun n _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) zetaSlopeSeries)
  linarith only [h]

#print axioms zetaSlope

end
end GPArithmetic.M149
