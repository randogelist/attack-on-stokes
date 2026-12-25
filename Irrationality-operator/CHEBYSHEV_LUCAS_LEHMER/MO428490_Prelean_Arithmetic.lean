import OMAStatements.S_mo_428490
import Mathlib.Tactic

/-!
MO-428490 arithmetic pre-Lean layer.
Static source candidate; not compiled by Leaner-04.
This file isolates exact N identities and elementary residue lemmas.
-/

namespace OMA.MO428490_Prelean_Arithmetic

open OMA.S_mo_428490

private theorem pow_two_odd_mod_three (q : ℕ) :
    2 ^ (2*q+1) % 3 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 2 ^ (2*(q+1)+1) = 4 * 2 ^ (2*q+1) := by ring
      rw [hpow]
      omega

private theorem pow_two_mod_five_1 (q : ℕ) :
    2 ^ (4*q+1) % 5 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 2 ^ (4*(q+1)+1) = 16 * 2 ^ (4*q+1) := by ring
      rw [hpow]
      omega

private theorem pow_two_mod_five_3 (q : ℕ) :
    2 ^ (4*q+3) % 5 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 2 ^ (4*(q+1)+3) = 16 * 2 ^ (4*q+3) := by ring
      rw [hpow]
      omega

private theorem pow_three_odd_mod_eight (q : ℕ) :
    3 ^ (2*q+1) % 8 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 3 ^ (2*(q+1)+1) = 9 * 3 ^ (2*q+1) := by ring
      rw [hpow]
      omega

private theorem pow_three_mod_sixteen_1 (q : ℕ) :
    3 ^ (4*q+1) % 16 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 3 ^ (4*(q+1)+1) = 81 * 3 ^ (4*q+1) := by ring
      rw [hpow]
      omega

private theorem pow_three_mod_sixteen_3 (q : ℕ) :
    3 ^ (4*q+3) % 16 = 11 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 3 ^ (4*(q+1)+3) = 81 * 3 ^ (4*q+3) := by ring
      rw [hpow]
      omega

/-- Exact Mersenne quotient identity for odd p. -/
theorem N_neg_two_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N (-2) p = ((2 ^ p - 1 : ℕ) : ℤ) := by
  unfold N
  have hneg : (-2 : ℤ) ^ p = -(2 ^ p : ℤ) := by
    have hodd : Odd p := Nat.odd_iff.mpr hp_odd
    rw [Odd.neg_pow hodd]
  have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  rw [hneg]
  have h1 : -(-(2 ^ p : ℤ)) - 1 = ((2 ^ p - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have h2 : (-(-2 : ℤ) - 1) = 1 := by norm_num
  rw [h1, h2, Int.ediv_one]

/-- Exact Wagstaff quotient identity for odd p. -/
theorem N_pos_two_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N 2 p = (((2 ^ p + 1) / 3 : ℕ) : ℤ) := by
  unfold N
  have h3 : (2 ^ p + 1) % 3 = 0 := by
    have hmod := pow_two_odd_mod_three (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hmul : 3 * ((2 ^ p + 1) / 3) = 2 ^ p + 1 := by omega
  have hnum : -(2 : ℤ) ^ p - 1 =
      (-3 : ℤ) * (((2 ^ p + 1) / 3 : ℕ) : ℤ) := by
    have hcast : (3 : ℤ) * (((2 ^ p + 1) / 3 : ℕ) : ℤ) =
        (2 : ℤ) ^ p + 1 := by exact_mod_cast hmul
    linarith
  have hden : (-2 : ℤ) - 1 = -3 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Exact base-3 Wagstaff quotient identity for odd p. -/
theorem N_pos_three_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N 3 p = (((3 ^ p + 1) / 4 : ℕ) : ℤ) := by
  unfold N
  have h4 : (3 ^ p + 1) % 4 = 0 := by
    have hmod := pow_three_odd_mod_eight (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hmul : 4 * ((3 ^ p + 1) / 4) = 3 ^ p + 1 := by omega
  have hnum : -(3 : ℤ) ^ p - 1 =
      (-4 : ℤ) * (((3 ^ p + 1) / 4 : ℕ) : ℤ) := by
    have hcast : (4 : ℤ) * (((3 ^ p + 1) / 4 : ℕ) : ℤ) =
        (3 : ℤ) ^ p + 1 := by exact_mod_cast hmul
    linarith
  have hden : (-3 : ℤ) - 1 = -4 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Exact base-3 repunit quotient identity for odd p. -/
theorem N_neg_three_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N (-3) p = (((3 ^ p - 1) / 2 : ℕ) : ℤ) := by
  unfold N
  have hneg : (-3 : ℤ) ^ p = -(3 ^ p : ℤ) := by
    have hodd : Odd p := Nat.odd_iff.mpr hp_odd
    rw [Odd.neg_pow hodd]
  have h2 : (3 ^ p - 1) % 2 = 0 := by
    have hmod := pow_three_odd_mod_eight (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hge : 1 ≤ 3 ^ p := Nat.one_le_pow p 3 (by omega)
  have hmul : 2 * ((3 ^ p - 1) / 2) = 3 ^ p - 1 := by omega
  have hnum : -(-3 : ℤ) ^ p - 1 =
      (2 : ℤ) * (((3 ^ p - 1) / 2 : ℕ) : ℤ) := by
    rw [hneg]
    have hcast : (2 : ℤ) * (((3 ^ p - 1) / 2 : ℕ) : ℤ) =
        ((3 ^ p - 1 : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    linarith
  have hden : -(-3 : ℤ) - 1 = 2 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

end OMA.MO428490_Prelean_Arithmetic
