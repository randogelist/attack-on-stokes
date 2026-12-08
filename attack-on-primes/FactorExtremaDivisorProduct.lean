import FactorExtremaExponentBox
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Divisor-count parity and the product of all divisors

Complementation pairs every divisor `d` with `n / d`.  The only possible
unpaired divisor is a square root of `n`.  This file records the corresponding
finite arithmetic:

* the divisor count is odd exactly for squares;
* the square of the product of all divisors is `n ^ τ(n)`;
* for a nonsquare, the product is `n ^ (τ(n) / 2)`;
* for a supplied square root `r`, the square case has the extra central factor
  `r`.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open Nat Finset List Finsupp
open scoped BigOperators

namespace FactorExtrema
namespace DivisorProduct

/-- Product of all positive divisors. -/
def divisorProduct (n : ℕ) : ℕ :=
  n.divisors.prod id

/-- A finite product of naturals is odd exactly when every factor is odd. -/
theorem odd_finset_prod_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    Odd (s.prod f) ↔ ∀ x ∈ s, Odd (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp [ha, Nat.odd_mul, ih]

/-- Divisor-count parity in prime-exponent coordinates. -/
theorem odd_card_divisors_iff_support_even {n : ℕ} (hn : n ≠ 0) :
    Odd n.divisors.card ↔
      ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  rw [Nat.card_divisors hn, odd_finset_prod_iff]
  constructor
  · intro h p hp
    exact Nat.not_odd_iff_even.mp
      (Nat.odd_add_one.mp (h p hp))
  · intro h p hp
    exact Nat.odd_add_one.mpr
      (Nat.not_odd_iff_even.mpr (h p hp))

/-- It is enough to check even multiplicity on the prime support. -/
theorem all_prime_factorizations_even_iff_support {n : ℕ} :
    (∀ p : ℕ, p.Prime → Even (n.factorization p)) ↔
      (∀ p ∈ n.primeFactors, Even (n.factorization p)) := by
  constructor
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)
  · intro h p hp
    by_cases hmem : p ∈ n.primeFactors
    · exact h p hmem
    · have hnot : p ∉ n.factorization.support := by
        simpa only [Nat.support_factorization] using hmem
      have hz : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [hz]

/-- Square criterion reconstructed inside the pinned 4.33 foundation. -/
private theorem isSquare_iff_even_factorization_local {n : ℕ} :
    IsSquare n ↔ ∀ (p : ℕ), p.Prime → Even (n.factorization p) := by
  by_cases h0 : n = 0
  · simp [h0]
  constructor
  · intro ⟨m, hmn⟩ p hp
    have hm : m ≠ 0 := mul_self_ne_zero.mp (hmn ▸ h0)
    simp [hmn, Nat.factorization_mul hm hm]
  · refine fun h =>
      ⟨n.factorization.prod (fun a b => a ^ (b / 2)), ?_⟩
    rw [← pow_two, ← powMonoidHom_apply, map_finsuppProd]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self h0]
    refine Finsupp.prod_congr fun p hp => ?_
    rw [powMonoidHom_apply, ← pow_mul,
      Nat.div_two_mul_two_of_even
        (h p (Nat.prime_of_mem_primeFactors hp))]

/-- The classical parity criterion: the divisor count is odd exactly for a
square. -/
theorem ODD_CARD_DIVISORS_IFF_SQUARE {n : ℕ} (hn : n ≠ 0) :
    Odd n.divisors.card ↔ IsSquare n := by
  calc
    Odd n.divisors.card ↔
        ∀ p ∈ n.primeFactors, Even (n.factorization p) :=
      odd_card_divisors_iff_support_even hn
    _ ↔ ∀ p : ℕ, p.Prime → Even (n.factorization p) :=
      all_prime_factorizations_even_iff_support.symm
    _ ↔ IsSquare n := isSquare_iff_even_factorization_local.symm

/-- Pairing every divisor with its complement gives the universal square
identity for the divisor product. -/
theorem DIVISOR_PRODUCT_SQUARE {n : ℕ} (hn : n ≠ 0) :
    divisorProduct n ^ 2 = n ^ n.divisors.card := by
  have hcomp :
      n.divisors.prod (fun d => n / d) = divisorProduct n := by
    simpa [divisorProduct] using
      (Nat.prod_div_divisors n (fun d : ℕ => d))
  calc
    divisorProduct n ^ 2 = divisorProduct n * divisorProduct n := by
      rw [pow_two]
    _ = n.divisors.prod (fun d => d) *
        n.divisors.prod (fun d => n / d) := by
      rw [hcomp]
      rfl
    _ = n.divisors.prod (fun d => d * (n / d)) := by
      rw [← Finset.prod_mul_distrib]
    _ = n.divisors.prod (fun _ => n) := by
      apply Finset.prod_congr rfl
      intro d hd
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = n ^ n.divisors.card := by simp

/-- If the divisor count is even, the product is the half-cardinality power
of `n`. -/
theorem divisorProduct_of_even_card {n : ℕ} (hn : n ≠ 0)
    (hcard : Even n.divisors.card) :
    divisorProduct n = n ^ (n.divisors.card / 2) := by
  obtain ⟨k, hk⟩ := hcard
  have hkhalf : n.divisors.card / 2 = k := by omega
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  calc
    divisorProduct n ^ 2 = n ^ n.divisors.card :=
      DIVISOR_PRODUCT_SQUARE hn
    _ = n ^ (k + k) := by rw [hk]
    _ = (n ^ k) ^ 2 := by rw [pow_add, pow_two]
    _ = (n ^ (n.divisors.card / 2)) ^ 2 := by rw [hkhalf]

/-- Exact product formula for a nonsquare integer. -/
theorem DIVISOR_PRODUCT_OF_NONSQUARE {n : ℕ} (hn : n ≠ 0)
    (hns : ¬ IsSquare n) :
    divisorProduct n = n ^ (n.divisors.card / 2) := by
  apply divisorProduct_of_even_card hn
  exact Nat.not_odd_iff_even.mp fun hodd =>
    hns ((ODD_CARD_DIVISORS_IFF_SQUARE hn).mp hodd)

/-- Exact product formula when a square root is supplied. -/
theorem DIVISOR_PRODUCT_OF_SQUARE_ROOT {n r : ℕ} (hn : n ≠ 0)
    (hr : n = r * r) :
    divisorProduct n =
      r * n ^ ((n.divisors.card - 1) / 2) := by
  have hs : IsSquare n := ⟨r, hr⟩
  have hodd : Odd n.divisors.card :=
    (ODD_CARD_DIVISORS_IFF_SQUARE hn).mpr hs
  obtain ⟨k, hk⟩ := hodd
  have hkhalf : (n.divisors.card - 1) / 2 = k := by omega
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  calc
    divisorProduct n ^ 2 = n ^ n.divisors.card :=
      DIVISOR_PRODUCT_SQUARE hn
    _ = n ^ (2 * k + 1) := by rw [hk]
    _ = n ^ k * n ^ k * n := by
      rw [show 2 * k + 1 = k + k + 1 by omega,
        pow_add, pow_add, pow_one]
    _ = n ^ k * n ^ k * (r * r) :=
      congrArg (fun x => n ^ k * n ^ k * x) hr
    _ = (r * n ^ k) ^ 2 := by
      rw [pow_two]
      ac_rfl
    _ = (r * n ^ ((n.divisors.card - 1) / 2)) ^ 2 := by
      rw [hkhalf]

/-- Bundled orbit-arithmetic package. -/
def DivisorOrbitArithmetic (n : ℕ) : Prop :=
  (Odd n.divisors.card ↔ IsSquare n) ∧
  divisorProduct n ^ 2 = n ^ n.divisors.card ∧
  (¬ IsSquare n →
    divisorProduct n = n ^ (n.divisors.card / 2)) ∧
  (∀ r, n = r * r →
    divisorProduct n = r * n ^ ((n.divisors.card - 1) / 2))

/-- Every positive integer has the exact divisor-orbit arithmetic. -/
theorem DIVISOR_ORBIT_ARITHMETIC {n : ℕ} (hn : 0 < n) :
    DivisorOrbitArithmetic n := by
  refine ⟨ODD_CARD_DIVISORS_IFF_SQUARE hn.ne',
    DIVISOR_PRODUCT_SQUARE hn.ne', ?_, ?_⟩
  · intro hns
    exact DIVISOR_PRODUCT_OF_NONSQUARE hn.ne' hns
  · intro r hr
    exact DIVISOR_PRODUCT_OF_SQUARE_ROOT hn.ne' hr

end DivisorProduct
end FactorExtrema
