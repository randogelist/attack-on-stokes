import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
Native finite identities for the King's Court / Bugeaud–Durand chain.
This file contains no conjectural remainder, occupancy or dimension claim.
The zero Fourier mode is the exact arithmetic-function convolution identity.
-/

namespace BugeaudDurand.Native

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

/-- All ternary digit words with digits 0 and 2, as an explicit finite list. -/
def digitWords : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => digitWords m ++ (digitWords m).map (fun a => a + 2 * 3 ^ m)

theorem BD_digit_words_length (m : ℕ) :
    (digitWords m).length = 2 ^ m := by
  induction m with
  | zero => simp [digitWords]
  | succ m ih => simp [digitWords, ih, pow_succ, Nat.mul_two]

/-- Evaluation of the word generating polynomial works over any commutative semiring. -/
def digitCharacter {R : Type*} [CommSemiring R] (z : R) (m : ℕ) : R :=
  ((digitWords m).map fun a => z ^ a).sum

private theorem sum_map_mul_right {R : Type*} [CommSemiring R]
    (l : List ℕ) (f : ℕ → R) (c : R) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

theorem BD_digit_character_step {R : Type*} [CommSemiring R]
    (z : R) (m : ℕ) :
    digitCharacter z (m + 1) = digitCharacter z m * (1 + z ^ (2 * 3 ^ m)) := by
  simp only [digitCharacter, digitWords, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, pow_add, sum_map_mul_right]
  ring

theorem BD_digit_character_product {R : Type*} [CommSemiring R]
    (z : R) (m : ℕ) :
    digitCharacter z m = ∏ j ∈ Finset.range m, (1 + z ^ (2 * 3 ^ j)) := by
  induction m with
  | zero => simp [digitCharacter, digitWords]
  | succ m ih => rw [BD_digit_character_step, ih, Finset.prod_range_succ]

/-- A fixed prefix translates the remaining digit-word generating function. -/
theorem BD_prefix_character {R : Type*} [CommSemiring R]
    (z : R) (m offset : ℕ) :
    (((digitWords m).map fun a => z ^ (a + offset)).sum) =
      (∏ j ∈ Finset.range m, (1 + z ^ (2 * 3 ^ j))) * z ^ offset := by
  simp only [pow_add, sum_map_mul_right]
  rw [← BD_digit_character_product]
  rfl

/-- Exact coprimality selector on the gcd divisor sum. -/
theorem BD_mobius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
      (1 : ArithmeticFunction ℤ) n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]

/-- Local arithmetic-function wrapper, because the native 4.33 cutout does
not include Mathlib.NumberTheory.ArithmeticFunction.Totient. The two
convolution identities use Nat.sum_totient and the existing Möbius inverse. -/
def bdTotient : ArithmeticFunction ℕ :=
  ⟨Nat.totient, Nat.totient_zero⟩

@[simp] theorem bdTotient_apply (n : ℕ) : bdTotient n = n.totient := rfl

theorem BD_totient_mul_zeta : bdTotient * ζ = ArithmeticFunction.id := by
  ext n
  simp_rw [ArithmeticFunction.mul_zeta_apply, ArithmeticFunction.id_apply,
    bdTotient_apply, Nat.sum_totient]

theorem BD_zeta_mul_totient : ζ * bdTotient = ArithmeticFunction.id := by
  rw [mul_comm, BD_totient_mul_zeta]

theorem BD_mobius_mul_id :
    (μ * ArithmeticFunction.id : ArithmeticFunction ℤ) = bdTotient := by
  rw [← BD_zeta_mul_totient, ArithmeticFunction.natCoe_mul, ← mul_assoc,
    ArithmeticFunction.moebius_mul_coe_zeta, one_mul]

/-- The arithmetic convolution giving the totient part of the zero mode. -/
theorem BD_totient_zero_mode (n : ℕ) :
    (ArithmeticFunction.moebius * ArithmeticFunction.id : ArithmeticFunction ℤ) n =
      (n.totient : ℤ) := by
  rw [BD_mobius_mul_id]
  rfl

/-- The two convolution terms of the zero Fourier mode combine exactly, for n ≠ 1. -/
theorem BD_zero_mode (n : ℕ) (hn : n ≠ 1) (c : ℤ) :
    2 * c * (ArithmeticFunction.moebius * ArithmeticFunction.id : ArithmeticFunction ℤ) n +
      (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n =
      2 * c * (n.totient : ℤ) := by
  rw [BD_totient_zero_mode, ArithmeticFunction.moebius_mul_coe_zeta]
  simp [ArithmeticFunction.one_apply_ne hn]

/-- Pair mass is the exact square of the one-point mass. -/
theorem BD_pair_mass {ι : Type*} (S : Finset ι) (H : ι → ℝ) :
    (∑ i ∈ S, H i) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, H i * H j := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

/-- Terminal collision identity from the at-most-one-hit criterion. -/
theorem BD_terminal_collision {ι : Type*} (S : Finset ι) (H : ι → ℕ)
    (hH : ∀ i ∈ S, H i = 0 ∨ H i = 1) :
    (∑ i ∈ S, H i ^ 2) = ∑ i ∈ S, H i := by
  apply Finset.sum_congr rfl
  intro i hi
  rcases hH i hi with h | h <;> simp [h]

/-- Reindex the quadratic collision energy by parents, before passing to any limit. -/
theorem BD_weighted_parent_sum {ι κ : Type*} (Parents : Finset ι) (Levels : Finset κ)
    (mass : ι → ℝ) (weight : κ → ℝ) (collision : ι → κ → ℝ) :
    (∑ l ∈ Levels, weight l * (∑ w ∈ Parents, mass w ^ 2 * collision w l)) =
      ∑ w ∈ Parents, mass w ^ 2 * (∑ l ∈ Levels, weight l * collision w l) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Finite block energy receiver, with the local arithmetic bound explicit. -/
theorem BD_weighted_parent_bound {ι κ : Type*} (Parents : Finset ι) (Levels : Finset κ)
    (mass : ι → ℝ) (weight : κ → ℝ) (collision : ι → κ → ℝ) (K : ℝ)
    (hK : ∀ w ∈ Parents, (∑ l ∈ Levels, weight l * collision w l) ≤ K) :
    (∑ l ∈ Levels, weight l * (∑ w ∈ Parents, mass w ^ 2 * collision w l)) ≤
      ∑ w ∈ Parents, mass w ^ 2 * K := by
  rw [BD_weighted_parent_sum]
  exact Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hK w hw) (sq_nonneg _)

#print axioms BD_digit_words_length
#print axioms BD_digit_character_product
#print axioms BD_prefix_character
#print axioms BD_mobius_divisor_sum
#print axioms BD_totient_zero_mode
#print axioms BD_zero_mode
#print axioms BD_pair_mass
#print axioms BD_terminal_collision
#print axioms BD_weighted_parent_sum
#print axioms BD_weighted_parent_bound

end BugeaudDurand.Native
