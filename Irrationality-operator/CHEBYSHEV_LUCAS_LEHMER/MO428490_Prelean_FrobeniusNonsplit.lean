import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_QuadraticUnit
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Splits

/-!
MO-428490 nonsplit-discriminant Frobenius pre-Lean bridge.
The key native fact is that X^(#K)-X splits completely over K.
Consequently any root of it in the algebraic closure is in the image
of K. A nonsquare discriminant makes traceUnit impossible to lie there.
Thus Frobenius cannot fix traceUnit and must send it to its reciprocal.
Static source candidate only; not compiled by Leaner-04.
-/

noncomputable section

open Polynomial

namespace OMA.MO428490_Prelean_FrobeniusNonsplit

variable {K : Type*} [Field K] [Fintype K] [NeZero (2 : K)]

open OMA.MO428490_Prelean_QuadraticUnit

/-- Every Frobenius-fixed element of the algebraic closure comes
from the finite base field. -/
theorem frobenius_fixed_mem_range (x : AlgebraicClosure K)
    (hx : FiniteField.frobeniusAlgHom K (AlgebraicClosure K) x = x) :
    x ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
  let f : Polynomial K := X ^ Fintype.card K - X
  have hroots : f.roots.card = f.natDegree := by
    dsimp [f]
    rw [FiniteField.roots_X_pow_card_sub_X K]
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    simp
  have hsplit : f.Splits := Polynomial.splits_iff_card_roots.mpr hroots
  have hf0 : f ≠ 0 := by
    dsimp [f]
    exact FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hpow : x ^ Fintype.card K = x := by
    simpa only [FiniteField.coe_frobeniusAlgHom] using hx
  have hxroot : (f.map (algebraMap K (AlgebraicClosure K))).IsRoot x := by
    simp [Polynomial.IsRoot, f, eval_map, hpow]
  exact hsplit.mem_range_of_isRoot hf0 hxroot

/-- A root of the reciprocal trace polynomial cannot come from K
when its discriminant is nonsquare. -/
theorem tracePolynomial_root_not_in_range
    (c : K) (hD : ¬ IsSquare (c^2 - 4))
    {x : AlgebraicClosure K}
    (hx : x^2 - algebraMap K (AlgebraicClosure K) c * x + 1 = 0) :
    x ∉ Set.range (algebraMap K (AlgebraicClosure K)) := by
  rintro ⟨a, ha⟩
  have hx' : a^2 - c * a + 1 = 0 := by
    apply (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K))
    simpa [ha, map_sub, map_mul, map_add, map_pow] using hx
  have hsquare : IsSquare (c^2 - 4) :=
    ⟨2*a-c, by nlinarith [hx']⟩
  exact hD hsquare

/-- In the nonsquare-discriminant branch, Frobenius sends the
selected trace unit to its reciprocal. -/
theorem frobenius_sends_traceUnit_to_inv_of_nonsquare
    (c : K) (hD : ¬ IsSquare (c^2 - 4)) :
    FiniteField.frobeniusAlgHom K (AlgebraicClosure K) (traceUnit c) =
      (traceUnit c)⁻¹ := by
  rcases frobenius_traceUnit_eq_or_inv (K := K) c with hfix | hinv
  · have hbase := frobenius_fixed_mem_range (K := K) (traceUnit c) hfix
    exact False.elim <|
      (tracePolynomial_root_not_in_range (K := K) c hD
        (traceUnit c) (traceUnit_sq (K := K) c)) hbase
  · exact hinv

/-- The nonsplit order bound is q+1. -/
theorem traceUnit_order_dvd_card_add_one_of_nonsquare
    (c : K) (hD : ¬ IsSquare (c^2 - 4)) :
    orderOf (traceUnit c) ∣ Fintype.card K + 1 := by
  have hswap :=
    frobenius_sends_traceUnit_to_inv_of_nonsquare (K := K) c hD
  have hq : (traceUnit c) ^ Fintype.card K = (traceUnit c)⁻¹ := by
    simpa only [FiniteField.coe_frobeniusAlgHom] using hswap
  have ht := traceUnit_ne_zero (K := K) c
  have hpow : (traceUnit c) ^ (Fintype.card K + 1) = 1 := by
    rw [pow_succ, hq]
    exact inv_mul_cancel₀ ht
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

end OMA.MO428490_Prelean_FrobeniusNonsplit
