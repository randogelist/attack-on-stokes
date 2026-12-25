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


private theorem pow_two_mod_five_1' (q : ℕ) : 2 ^ (4*q+1) % 5 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 2^(4*(q+1)+1) = 16*2^(4*q+1) := by ring
      rw [hpow]
      omega

private theorem pow_two_mod_five_3' (q : ℕ) : 2 ^ (4*q+3) % 5 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpow : 2^(4*(q+1)+3) = 16*2^(4*q+3) := by ring
      rw [hpow]
      omega

/-- The two Wagstaff indices for a=2. -/
theorem idx_pos_two_mod1 {p : ℕ} (hp : p % 4 = 1) :
    idx 2 (p : ℤ) = 2 := by
  unfold idx
  norm_num
  have hev : Even (((p : ℤ) - 1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

theorem idx_pos_two_mod3 {p : ℕ} (hp : p % 4 = 3) :
    idx 2 (p : ℤ) = 4 := by
  unfold idx
  norm_num
  have hodd : Odd (((p : ℤ) - 1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

/-- The two Mersenne indices for a=-2. -/
theorem idx_neg_two_mod1 {p : ℕ} (hp : p % 4 = 1) :
    idx (-2) (p : ℤ) = 2 := by
  unfold idx
  norm_num
  have hodd : Odd (((p : ℤ) + 1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

theorem idx_neg_two_mod3 {p : ℕ} (hp : p % 4 = 3) :
    idx (-2) (p : ℤ) = 0 := by
  unfold idx
  norm_num
  have hev : Even (((p : ℤ) + 1) / 2).toNat := by
    refine ⟨p / 4 + 1, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

/-- Base-3 Wagstaff index is determined by the modulus of its quotient. -/
theorem idx_pos_three_mod1 {w : ℕ} (hw : w % 4 = 1) :
    idx 3 (w : ℤ) = 3 := by
  unfold idx
  norm_num
  have hev : Even (((w : ℤ) - 1) / 2).toNat := by
    refine ⟨w / 4, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

theorem idx_pos_three_mod3 {w : ℕ} (hw : w % 4 = 3) :
    idx 3 (w : ℤ) = 5 := by
  unfold idx
  norm_num
  have hodd : Odd (((w : ℤ) - 1) / 2).toNat := by
    refine ⟨w / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

/-- Base-3 repunit index collapses to 3 when the quotient is 1 mod 4. -/
theorem idx_neg_three_mod1 {m : ℕ} (hm : m % 4 = 1) :
    idx (-3) (m : ℤ) = 3 := by
  unfold idx
  norm_num
  have hodd : Odd (((m : ℤ) + 1) / 2).toNat := by
    refine ⟨m / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

/-- Discriminant coprimality for the two c=3 families. -/
theorem coprime_five_of_not_dvd {n : ℕ} (h : n % 5 ≠ 0) :
    Nat.Coprime n 5 :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega) |>.symm

/-- Discriminant coprimality for the two c=4 families. -/
theorem coprime_twelve_of_odd_not_three {n : ℕ}
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    IsCoprime (n : ℤ) 12 := by
  have hc2 : Nat.Coprime n 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm
  have hc3 : Nat.Coprime n 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)).symm
  have hc4 : Nat.Coprime n 4 := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc2.pow_right 2
  have hc12 : Nat.Coprime n 12 := by
    simpa [show (12 : ℕ) = 4 * 3 by norm_num] using hc4.mul_right hc3
  exact hc12.isCoprime

end OMA.MO428490_Prelean_Arithmetic
