import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDifference
import AttackOnTPC.RHTPC.ReverseProof.Spine.LogRemainder
import AttackOnTPC.RHTPC.ReverseProof.Spine.PrimeTail
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Differentiating the main Dirichlet series

At n = 1 the inverse logarithm is zero. Its logarithmic multiple
therefore gives 1 minus the delta sequence. Separating the primes
from the higher prime powers in Λ gives the other two terms.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def primeMain (n : ℕ) : ℂ := (mellinMain n : ℂ)

theorem primeMain_bound (n : ℕ) (hn : n ≠ 0) :
    ‖primeMain n‖ ≤ (Real.log 2)⁻¹ + 1 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [primeMain, Complex.norm_real, Real.norm_eq_abs, mellinMain]
  by_cases h : n = 1
  · subst n
    simp only [Nat.cast_one, Real.log_one, inv_zero, Nat.not_prime_one,
      if_false, sub_zero, abs_zero]
    positivity
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn2
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_pos (inv_pos.mpr (hp.trans_le hl))]
    exact inv_anti₀ hp hl
  · rw [abs_neg]
    split <;> norm_num

theorem primeMain_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable primeMain s :=
  LSeriesSummable_of_bounded_of_one_lt_re primeMain_bound hs

theorem primeMain_abscissa : LSeries.abscissaOfAbsConv primeMain ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨_,primeMain_bound⟩

private theorem logMul_primeMain {n : ℕ} (hn : n ≠ 0) :
    LSeries.logMul primeMain n =
      ((1 : ℕ → ℂ) - LSeries.delta -
        (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) + higherMangoldt) n := by
  by_cases h1 : n = 1
  · subst n
    simp [LSeries.logMul, LSeries.delta, higherMangoldt]
  have hl : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hl' : (Real.log n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  simp only [LSeries.logMul, ← Complex.natCast_log, primeMain, mellinMain,
    Complex.ofReal_sub, Complex.ofReal_inv, Pi.add_apply, Pi.sub_apply, Pi.one_apply,
    LSeries.delta, if_neg h1, higherMangoldt]
  by_cases hp : n.Prime
  · rw [if_pos hp, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp,
      Complex.ofReal_one, mul_sub, mul_inv_cancel₀ hl']
    ring
  · rw [if_neg hp, if_neg hp, Complex.ofReal_zero, sub_zero, mul_inv_cancel₀ hl']
    ring

theorem primeMain_derivative {s : ℂ} (hs : 1 < s.re) :
    deriv (LSeries primeMain) s = 1 - riemannZeta s - logDeriv riemannZeta s -
      LSeries higherMangoldt s := by
  have ha : LSeries.abscissaOfAbsConv primeMain < s.re :=
    primeMain_abscissa.trans_lt (by exact_mod_cast hs)
  have ho : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have hd : LSeriesSummable LSeries.delta s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs
    intro n _
    unfold LSeries.delta
    split <;> simp
  have hm := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht := higher_summable (s := s) (by linarith only [hs])
  rw [LSeries_deriv ha, LSeries_congr logMul_primeMain s,
    LSeries_add ((ho.sub hd).sub hm) ht, LSeries_sub (ho.sub hd) hm,
    LSeries_sub ho hd, LSeries_delta, Pi.one_apply, LSeries_one_eq_riemannZeta hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply, neg_div]
  ring

end AttackOnTPC.RHTPC
