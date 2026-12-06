/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/
import OddZetaConditional.Zeta3Native.FiniteDenominator
import Lean.Elab.Tactic.Grind
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith

/-!
# Finite Mangoldt arithmetic for the native zeta-three denominator

The finite factorization and prime-power reindexing arguments are adapted
from Mathlib/NumberTheory/Chebyshev.lean at
db584cd6d46c92f209a44c0f1c829460d327499d, by Alastair Irving, Terry Tao,
and Ruben Van de Velde. Only finite arithmetic is retained here.

The denominator is the actual finite LCM from FiniteDenominator. The function
`psi` is the actual von Mangoldt sum, including the zero term, used by the
principal-character arithmetic input. The auxiliary prime set is defined by
filtering a finite interval, so this module does not use a prime-counting
definition or an asymptotic prime-counting theorem.
-/

set_option autoImplicit false
noncomputable section

open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open scoped BigOperators

namespace Zeta3Native.FiniteArithmetic

/-- The literal finite von Mangoldt sum, with a real cutoff. -/
def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private def primesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter Nat.Prime

private theorem mem_primesUpTo {p n : ℕ} :
    p ∈ primesUpTo n ↔ p ≤ n ∧ p.Prime := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩

private theorem prime_of_mem_primesUpTo {p n : ℕ}
    (hp : p ∈ primesUpTo n) : p.Prime :=
  (mem_primesUpTo.mp hp).2

private theorem le_of_mem_primesUpTo {p n : ℕ}
    (hp : p ∈ primesUpTo n) : p ≤ n :=
  (mem_primesUpTo.mp hp).1

private theorem denominator_ne_zero (n : ℕ) : denominator n ≠ 0 :=
  (denominator_pos n).ne'

private theorem factorization_denominator (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (denominator n).factorization p = p.log n := by
  rw [denominator, Finset.factorization_lcm (fun _ _ ↦ by grind)]
  have := hp.one_lt
  refine le_antisymm ?_ ?_
  · simp only [Finset.sup_le_iff, mem_Icc, and_imp]
    exact fun m _ h ↦ le_log_of_pow_le this
      (le_of_dvd (by grind) (ordProj_dvd m p) |>.trans h)
  rcases le_or_gt p n with _ | h
  · have := pow_log_le_self p (x := n) (by linarith)
    grw [← le_sup (b := p ^ p.log n) (by grind)]
    simp [hp]
  simp [log_of_lt h]

private theorem primeFactors_denominator (n : ℕ) :
    primeFactors (denominator n) = primesUpTo n := by
  ext p
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := prime_of_mem_primeFactors h
    rw [← support_factorization, Finsupp.mem_support_iff,
      factorization_denominator _ this] at h
    simp_all [mem_primesUpTo]
  · refine Prime.mem_primeFactors (prime_of_mem_primesUpTo h) (dvd_lcm ?_)
      (denominator_ne_zero n)
    exact mem_Icc.mpr ⟨(prime_of_mem_primesUpTo h).one_le, le_of_mem_primesUpTo h⟩

private theorem denominator_eq_prod (n : ℕ) :
    denominator n =
      ∏ p ∈ primesUpTo n, p ^ ((denominator n).factorization p) := by
  conv_lhs => rw [← prod_factorization_pow_eq_self (denominator_ne_zero n)]
  rw [prod_factorization_eq_prod_primeFactors]
  congr
  exact primeFactors_denominator n

private theorem denominator_eq_prod_pow_log (n : ℕ) :
    denominator n = ∏ p ∈ primesUpTo n, p ^ p.log n := by
  rw [denominator_eq_prod]
  exact Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·)
    (factorization_denominator n (prime_of_mem_primesUpTo hp))

private theorem psi_eq_sum_Ioc (x : ℝ) :
    psi x = ∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [psi, ← add_sum_Ioc_eq_sum_Icc] <;> simp

private theorem psi_eq_sum_mul_log_prime (n : ℕ) :
    psi n = ∑ p ∈ primesUpTo n, p.log n * log p := calc
  _ = ∑ m ∈ Icc 1 n, Λ m := by
    simp [psi_eq_sum_Ioc, ← Icc_add_one_left_eq_Ioc]
  _ = ∑ m ∈ ((Icc 1 n).filter Prime).biUnion
      (fun p ↦ image (p ^ ·) (Icc 1 (p.log n))), Λ m := by
    refine (sum_subset (fun q hq ↦ ?_) fun x hx ↦ ?_).symm
    · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
      obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
      exact ⟨by grind, pow_le_of_le_log (by linarith) hk⟩
    · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image, not_exists,
        not_and, and_imp, vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
      contrapose!
      rintro ⟨p, k, hp, hk, rfl⟩
      simp only [mem_Icc] at hx
      have hpn : p ≤ n := (le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hx.2
      exact ⟨p, ⟨hp.one_le, hpn, hp,
        ⟨k, ⟨by lia, le_log_of_pow_le hp.one_lt hx.2, rfl⟩⟩⟩⟩
  _ = ∑ p ∈ Icc 1 n with p.Prime,
      ∑ q ∈ image (fun k ↦ p ^ k) (Icc 1 (p.log n)), Λ q := by
    rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Prime.pow_inj']]
  _ = ∑ p ∈ primesUpTo n, ∑ k ∈ Icc 1 (p.log n), Λ (p ^ k) := by
    refine sum_congr rfl fun p hp ↦ ?_
    exact sum_image fun a _ b _ hab ↦
      Nat.pow_right_injective (prime_of_mem_primesUpTo hp).two_le hab
  _ = ∑ p ∈ primesUpTo n, ∑ k ∈ Icc 1 (p.log n), log p := by
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
    rw [vonMangoldt_apply_pow (by grind),
      vonMangoldt_apply_prime (prime_of_mem_primesUpTo hp)]
  _ = _ := by simp

/-- The logarithm of the actual finite denominator is the literal Mangoldt sum. -/
theorem log_denominator_eq_psi (n : ℕ) :
    Real.log (Zeta3Native.denominator n : ℝ) = psi (n : ℝ) := by
  symm
  rw [denominator_eq_prod_pow_log, Nat.cast_prod,
    Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (prime_of_mem_primesUpTo hp).ne_zero))]
  simp [psi_eq_sum_mul_log_prime]

end Zeta3Native.FiniteArithmetic
