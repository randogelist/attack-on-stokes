import OddZetaConditional.Zeta7RoundedEuler
import OddZetaConditional.Zeta7PositiveEuler

/-!
# Explicit carry witnesses for the actual zeta(7)

A nonzero integer carry between consecutive rounded Euler lower endpoints
produces a successful diagonal checker at one of those two indices.
The choice of index is executable. Cofinal nonzero carries remain an
explicit arithmetic input; this module does not construct that input.

PREPARED_SOURCE: this extension has not yet passed native elaboration.
It extends the separately recorded native work pass for the diagonal
equivalence at source b77aa2b2fede16030a0bf6dd42697cd6c8905d67.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7CarryWitness

open Zeta7EulerCertificate Zeta7DiagonalEuler Zeta7DiagonalEquivalence
open Zeta7RoundedEuler

/-- The exact integer defect in the factorial recurrence. -/
def eulerCarry (k : ℕ) : ℤ :=
  roundedEuler (k + 1) - ((k : ℤ) + 1) * roundedEuler k

/-- Consecutive sufficiently small factorial errors force the integer
approximations to obey the factorial recurrence. -/
theorem integer_recurrence_of_small_errors (x : ℝ) (k : ℕ) (u v : ℤ)
    (hk : |(k.factorial : ℝ) * x - (u : ℝ)| ≤ 1 / ((k : ℝ) + 2))
    (hk1 : |((k + 1).factorial : ℝ) * x - (v : ℝ)| ≤
      1 / (((k + 1 : ℕ) : ℝ) + 2)) :
    v = ((k : ℤ) + 1) * u := by
  have h2 : 0 < (k : ℝ) + 2 := by positivity
  have h3 : 0 < (k : ℝ) + 3 := by positivity
  have ha : |((k : ℝ) + 1) *
      ((k.factorial : ℝ) * x - (u : ℝ))| ≤
      ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (k : ℝ) + 1)
  have hb : |((k + 1).factorial : ℝ) * x - (v : ℝ)| ≤
      1 / ((k : ℝ) + 3) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 2 = 3 by norm_num] using hk1
  have hsum : ((k : ℝ) + 1) / ((k : ℝ) + 2) +
      1 / ((k : ℝ) + 3) < 1 := by
    have he : ((k : ℝ) + 1) / ((k : ℝ) + 2) +
        1 / ((k : ℝ) + 3) =
        1 - 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      field_simp [h2.ne', h3.ne'] <;> ring
    rw [he]
    exact sub_lt_self 1 (one_div_pos.mpr (mul_pos h2 h3))
  let d : ℤ := v - ((k : ℤ) + 1) * u
  have hd : (d : ℝ) =
      ((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (u : ℝ)) -
      (((k + 1).factorial : ℝ) * x - (v : ℝ)) := by
    dsimp [d]
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hla := (abs_le.mp ha).1
  have hua := (abs_le.mp ha).2
  have hlb := (abs_le.mp hb).1
  have hub := (abs_le.mp hb).2
  have hlo : (-1 : ℝ) < (d : ℝ) := by linarith
  have hhi : (d : ℝ) < 1 := by linarith
  have hli : (-1 : ℤ) < d := by exact_mod_cast hlo
  have hri : d < (1 : ℤ) := by exact_mod_cast hhi
  have hd0 : d = 0 := by omega
  exact sub_eq_zero.mp hd0

/-- Two failed diagonal checks force the exact carry to vanish. -/
theorem carry_eq_zero_of_two_failures (k : ℕ) (hk : 2 ≤ k)
    (h0 : eulerCheck k (k * k) = false)
    (h1 : eulerCheck (k + 1) ((k + 1) * (k + 1)) = false) :
    eulerCarry k = 0 := by
  have hstep := integer_recurrence_of_small_errors (oddZeta 3) k
    (roundedEuler k) (roundedEuler (k + 1))
    (roundedEuler_error_lt_of_check_false k hk h0).le
    (roundedEuler_error_lt_of_check_false (k + 1) (by omega) h1).le
  exact sub_eq_zero.mpr hstep

/-- A nonzero integer carry supplies a successful checker at one of two
explicit consecutive indices. No cofinality hypothesis is used here. -/
theorem nonzero_carry_gives_witness (k : ℕ) (hk : 2 ≤ k)
    (hne : eulerCarry k ≠ 0) :
    eulerCheck k (k * k) = true ∨
      eulerCheck (k + 1) ((k + 1) * (k + 1)) = true := by
  by_cases h0 : eulerCheck k (k * k) = true
  · exact Or.inl h0
  by_cases h1 : eulerCheck (k + 1) ((k + 1) * (k + 1)) = true
  · exact Or.inr h1
  have hf0 : eulerCheck k (k * k) = false := by
    cases he : eulerCheck k (k * k) <;> simp_all
  have hf1 : eulerCheck (k + 1) ((k + 1) * (k + 1)) = false := by
    cases he : eulerCheck (k + 1) ((k + 1) * (k + 1)) <;> simp_all
  exact False.elim (hne (carry_eq_zero_of_two_failures k hk hf0 hf1))

/-- Execute the first check and select the successful member of the pair
when the nonzero-carry certificate is supplied. -/
def carryWitnessIndex (k : ℕ) : ℕ :=
  if eulerCheck k (k * k) = true then k else k + 1

theorem carryWitnessIndex_spec (k : ℕ) (hk : 2 ≤ k)
    (hne : eulerCarry k ≠ 0) :
    k ≤ carryWitnessIndex k ∧ carryWitnessIndex k ≤ k + 1 ∧
      eulerCheck (carryWitnessIndex k)
        (carryWitnessIndex k * carryWitnessIndex k) = true := by
  unfold carryWitnessIndex
  split_ifs with h
  · exact ⟨le_rfl, Nat.le_succ k, h⟩
  · exact ⟨Nat.le_succ k, le_rfl,
      (nonzero_carry_gives_witness k hk hne).resolve_left h⟩

/-- Any nonzero modular residue certifies that the carry itself is nonzero.
The local implication does not require the modulus to be prime. -/
theorem nonzero_modular_carry_gives_witness (k : ℕ) (p : ℤ) (hk : 2 ≤ k)
    (hmod : eulerCarry k % p ≠ 0) :
    eulerCheck k (k * k) = true ∨
      eulerCheck (k + 1) ((k + 1) * (k + 1)) = true := by
  apply nonzero_carry_gives_witness k hk
  intro hzero
  apply hmod
  simp only [hzero, Int.zero_emod]

/-- OPEN arithmetic input: nonzero carries at arbitrarily large indices. -/
def CofinalCarryCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧ eulerCarry k ≠ 0

/-- The executable local witness construction assembles a diagonal
certificate from the explicitly supplied cofinal carry input. -/
theorem diagonalCertificate_of_cofinalCarry (C : CofinalCarryCertificate) :
    DiagonalEulerCertificate := by
  intro N
  obtain ⟨k, hk, hcarry⟩ := C N
  have hk2 : 2 ≤ k := le_trans (le_max_right N 2) hk
  obtain ⟨hlo, _, hcheck⟩ := carryWitnessIndex_spec k hk2 hcarry
  exact ⟨carryWitnessIndex k, le_trans hk hlo, hcheck⟩

/-- Conditional receiver for the actual zeta(7); no inhabitant of the
cofinal carry certificate is asserted. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_CARRY (C : CofinalCarryCertificate) :
    Irrational (oddZeta 3) :=
  ZETA7_DIAGONAL_EULER_IFF.mp (diagonalCertificate_of_cofinalCarry C)

/- Exact finite examples. Evaluation is performed by ordinary Lean `decide`
on the assigned native worker, never by assistant-local execution. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem eulerCheck_four : eulerCheck 4 16 = true := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem roundedEuler_four : roundedEuler 4 = 24 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem roundedEuler_five : roundedEuler 5 = 121 := by decide

theorem eulerCarry_four : eulerCarry 4 = 1 := by
  change roundedEuler 5 - (5 : ℤ) * roundedEuler 4 = 1
  rw [roundedEuler_four, roundedEuler_five]
  norm_num

theorem eulerCarry_four_mod_two : eulerCarry 4 % 2 ≠ 0 := by
  rw [eulerCarry_four]
  norm_num

/-- A finite initial range only; this does not establish cofinal success. -/
theorem diagonal_witness_up_to_four (N : ℕ) (hN : N ≤ 4) :
    ∃ k : ℕ, max N 2 ≤ k ∧ eulerCheck k (k * k) = true := by
  refine ⟨4, max_le hN (by decide), ?_⟩
  exact eulerCheck_four

end AttackOnZeta.Zeta7CarryWitness
