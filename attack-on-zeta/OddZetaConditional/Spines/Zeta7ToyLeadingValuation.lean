import Mathlib

/-!
# Exact leading-coefficient arithmetic for the fixed-q = 13 toy

The poles are `26, 39, ..., 182`, and the numerator is `(t + 169)^78`.
This module defines the positive natural-number product

  `(∏ j, j^6) * (∏ j, (j^2 - 169)^78)`

and proves that its 13-adic valuation is exactly `2268`. The two contributions
are proved separately: `84` and `2184`. Only small factor valuations are
evaluated; the large leading-coefficient integer is not expanded.

The last theorem records the numerical normalization difference from a
content valuation of `-13`. It does not assert that a determinant has that
content, and it does not identify this fixed-q toy with the growing filter
schedule. Those are separate bridges.

Prepared source is distinct from a native work pass or final certification.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ToyLeadingValuation

open scoped BigOperators
open Finset

private instance thirteenPrime : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Indexing `b = 0, ..., 12` gives the thirteen poles `26, ..., 182`. -/
def toyPole (b : Fin 13) : ℕ := 13 * (b.val + 2)

/-- The positive difference between the squared pole and the squared root. -/
def toyGap (b : Fin 13) : ℕ := toyPole b ^ 2 - 169

def toyPoleProduct : ℕ := ∏ b : Fin 13, toyPole b ^ 6

def toyGapProduct : ℕ := ∏ b : Fin 13, toyGap b ^ 78

/-- The explicit magnitude appearing in the toy leading-coefficient formula. -/
def toyLeadingMagnitude : ℕ := toyPoleProduct * toyGapProduct

theorem toyPole_pos (b : Fin 13) : 0 < toyPole b := by
  unfold toyPole
  positivity

theorem toyGap_factor (b : Fin 13) :
    toyGap b = 13 ^ 2 * ((b.val + 2) ^ 2 - 1) := by
  unfold toyGap toyPole
  rw [mul_pow, Nat.mul_sub_left_distrib] <;> norm_num

private lemma baseGap_pos (b : Fin 13) : 0 < (b.val + 2) ^ 2 - 1 := by
  have hb : 2 ≤ b.val + 2 := by omega
  apply Nat.sub_pos_of_lt
  nlinarith

theorem toyGap_pos (b : Fin 13) : 0 < toyGap b := by
  rw [toyGap_factor]
  exact Nat.mul_pos (by norm_num) (baseGap_pos b)

private lemma val13_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 13 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 13 (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simp
  | @insert a s ha ih =>
      intro hf
      have ha0 : f a ≠ 0 := hf a (by simp)
      have hs0 : ∀ i ∈ s, f i ≠ 0 := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValNat.mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma val13_small {n : ℕ} (hn2 : 2 ≤ n) (hn14 : n ≤ 14) :
    padicValNat 13 n = if n = 13 then 1 else 0 := by
  by_cases hn : n = 13
  · subst n
    simp
  · rw [if_neg hn]
    apply padicValNat.eq_zero_of_not_dvd
    interval_cases n <;> norm_num at *

/-- Every pole has one factor 13, with one additional factor at `169`. -/
theorem toyPole_valuation (b : Fin 13) :
    padicValNat 13 (toyPole b) = 1 + (if b.val + 2 = 13 then 1 else 0) := by
  have hb : b.val + 2 ≤ 14 := by have := b.isLt; omega
  unfold toyPole
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self,
    val13_small (by omega) hb]

private lemma val13_baseGap (b : Fin 13) :
    padicValNat 13 ((b.val + 2) ^ 2 - 1) =
      if b.val + 2 = 12 ∨ b.val + 2 = 14 then 1 else 0 := by
  by_cases h12 : b.val + 2 = 12
  · rw [if_pos (Or.inl h12), h12]
    change padicValNat 13 (13 * 11) = 1
    rw [padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 13 ∣ 11)] <;> norm_num
  · by_cases h14 : b.val + 2 = 14
    · rw [if_pos (Or.inr h14), h14]
      change padicValNat 13 (13 * 15) = 1
      rw [padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 13 ∣ 15)] <;> norm_num
    · rw [if_neg (not_or.mpr ⟨h12, h14⟩)]
      apply padicValNat.eq_zero_of_not_dvd
      fin_cases b <;> norm_num at *

/-- Each squared difference contributes two factors 13; the poles `156`
and `182` contribute one more factor each. -/
theorem toyGap_valuation (b : Fin 13) :
    padicValNat 13 (toyGap b) =
      2 + (if b.val + 2 = 12 ∨ b.val + 2 = 14 then 1 else 0) := by
  rw [toyGap_factor,
    padicValNat.mul (by norm_num) (baseGap_pos b).ne',
    padicValNat.prime_pow, val13_baseGap]

theorem sum_toyPole_valuations :
    (∑ b : Fin 13, padicValNat 13 (toyPole b)) = 14 := by
  simp_rw [toyPole_valuation] <;> norm_num [Fin.sum_univ_succ]

theorem sum_toyGap_valuations :
    (∑ b : Fin 13, padicValNat 13 (toyGap b)) = 28 := by
  simp_rw [toyGap_valuation] <;> norm_num [Fin.sum_univ_succ]

theorem toyPoleProduct_ne_zero : toyPoleProduct ≠ 0 := by
  unfold toyPoleProduct
  exact Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero 6 (toyPole_pos b).ne'

theorem toyGapProduct_ne_zero : toyGapProduct ≠ 0 := by
  unfold toyGapProduct
  exact Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero 78 (toyGap_pos b).ne'

theorem toyLeadingMagnitude_ne_zero : toyLeadingMagnitude ≠ 0 :=
  mul_ne_zero toyPoleProduct_ne_zero toyGapProduct_ne_zero

theorem toyLeadingMagnitude_pos : 0 < toyLeadingMagnitude :=
  Nat.pos_of_ne_zero toyLeadingMagnitude_ne_zero

theorem toyPoleProduct_valuation : padicValNat 13 toyPoleProduct = 84 := by
  unfold toyPoleProduct
  rw [val13_prod Finset.univ (fun b : Fin 13 => toyPole b ^ 6)
    (fun b _ => pow_ne_zero 6 (toyPole_pos b).ne')]
  simp_rw [padicValNat.pow]
  rw [← Finset.mul_sum, sum_toyPole_valuations] <;> norm_num

theorem toyGapProduct_valuation : padicValNat 13 toyGapProduct = 2184 := by
  unfold toyGapProduct
  rw [val13_prod Finset.univ (fun b : Fin 13 => toyGap b ^ 78)
    (fun b _ => pow_ne_zero 78 (toyGap_pos b).ne')]
  simp_rw [padicValNat.pow]
  rw [← Finset.mul_sum, sum_toyGap_valuations] <;> norm_num

/-- The exact valuation of the explicit leading-coefficient magnitude. -/
theorem toyLeadingMagnitude_valuation : padicValNat 13 toyLeadingMagnitude = 2268 := by
  unfold toyLeadingMagnitude
  rw [padicValNat.mul toyPoleProduct_ne_zero toyGapProduct_ne_zero,
    toyPoleProduct_valuation, toyGapProduct_valuation] <;> norm_num

/-- Rational readout for a later polynomial-normalization bridge. -/
theorem toyLeadingMagnitude_rational_valuation :
    padicValRat 13 (toyLeadingMagnitude : ℚ) = 2268 := by
  rw [padicValRat.of_nat, toyLeadingMagnitude_valuation] <;> norm_num

/-- The numerical valuation difference when the content valuation is `-13`.
This theorem supplies no determinant-content hypothesis or bridge. -/
theorem toyNormalizationExponent_readout :
    padicValRat 13 (toyLeadingMagnitude : ℚ) - (-13 : ℤ) = 2281 := by
  rw [toyLeadingMagnitude_rational_valuation] <;> norm_num

end AttackOnZeta.Zeta7ToyLeadingValuation
