import RHRed.Provider
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CX_PNT_Q_FOURTH.main
import Mathlib.NumberTheory.Chebyshev

/-!
# The rational prime product from the RHRed square estimate

The normalized weight of each higher prime power is at most one.
Chebyshev's bound for ψ − θ therefore preserves the square-root error.
This comparison concerns rational primes only.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open Filter
open Secondgen.Admission.OddURH.PrincipalFourth
open Secondgen.Admission.OddURH.SplitPNT

private theorem mangoldt_le (N : ℕ) (hN : 0 < (N : ℝ)) :
    RHRed.primeSum N ≤ (N : ℝ) * (riesz primeWeight N +
      (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) := by
  have hr : riesz primeWeight N =
      ∑ n ∈ Finset.Icc 0 N, (1 - (n : ℝ) / (N : ℝ)) * primeWeight n := by
    have hset : Finset.Icc 0 N = Finset.range (N + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [riesz, hset, Finset.sum_range_succ, div_self hN.ne', sub_self, zero_mul, add_zero]
  have hc : Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) =
      ∑ n ∈ Finset.Icc 0 N, if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    have hset : Finset.Icc 0 N = insert 0 (Finset.Ioc 0 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter,
      hset, Finset.sum_insert (by simp : 0 ∉ Finset.Ioc 0 N)]
    simp
  rw [RHRed.primeSum, hr, hc, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · rw [primeWeight, if_pos hp, if_neg (not_not.mpr hp), add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    apply le_of_eq
    field_simp [hN.ne'] <;> ring
  · rw [primeWeight, if_neg hp, if_pos hp, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg n))
      ArithmeticFunction.vonMangoldt_nonneg

/-- One constant works at every positive square, including the first one. -/
theorem primeProductSquare :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      ((n^2 : ℕ) : ℝ) / 2 - B * Real.sqrt ((n^2 : ℕ) : ℝ) ≤
        Real.log (primeProduct (n^2) : ℝ) / ((n^2 : ℕ) : ℝ) := by
  obtain ⟨K, hK, lower⟩ := RHRed.primeSquareLower
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨K + |c|, add_nonneg hK (abs_nonneg _), ?_⟩
  intro n hn
  have hn0 : 0 < n := hn
  have hp : 0 < ((n^2 : ℕ) : ℝ) := by positivity
  have hw : ((n^2 : ℕ) : ℝ) / 2 - K * Real.sqrt ((n^2 : ℕ) : ℝ) ≤
      riesz primeWeight (n^2) +
        (Chebyshev.psi ((n^2 : ℕ) : ℝ) - Chebyshev.theta ((n^2 : ℕ) : ℝ)) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    refine le_trans ?_ ((lower n hn).trans (mangoldt_le (n^2) hp))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]
    exact le_of_eq (by ring)
  have herr := (hc ((n^2 : ℕ) : ℝ)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.sqrt_nonneg _))
  rw [log_product_riesz]
  linarith only [hw, herr]

/-- The principal fourth-power input, with no tower or selected-family data. -/
theorem principalCX : CX_PNT_Q_FOURTH := by
  obtain ⟨B, hB, lower⟩ := primeProductSquare
  intro a ha _
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hs := lower (m^2) (one_le_pow₀ hm)
  rw [show (m^2)^2 = m^4 by ring] at hs
  have hx : (1 : ℝ) ≤ ((m^4 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m^4 from one_le_pow₀ hm)
  have hpow : Real.sqrt ((m^4 : ℕ) : ℝ) ≤ ((m^4 : ℕ) : ℝ)^a := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx ha.le
  exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hpow hB)) hs

theorem principalCX_RH : _root_.RiemannHypothesis :=
  riemannHypothesis_of_CX_PNT_Q_FOURTH principalCX

#print axioms primeProductSquare
#print axioms principalCX
#print axioms principalCX_RH

end RHRedURH

end
