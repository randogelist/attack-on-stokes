import Mathlib

/-!
The power of two in 3^(2^r) - 1 controls the number of admissible
counts after a carry-free block in BXM.2. All congruences use natural
numbers, so the coefficient may be the absolute value of a signed one.
-/

set_option maxHeartbeats 1500000

namespace CollatzRS20

/-- Exact odd quotient, starting from 3² = 1 + 8. -/
private theorem bxm_three_witness (m : ℕ) :
    ∃ z : ℕ, 3 ^ (2 ^ (m + 1)) = 1 + 2 ^ (m + 3) * (2 * z + 1) := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 2 ^ (m + 1) * (2 * z + 1)^2, ?_⟩
    have hp : (2 : ℕ) ^ (m + 3) = 2 ^ (m + 1) * 4 := by
      exact pow_add 2 (m + 1) 2
    change 3 ^ (2 ^ ((m + 1) + 1)) = 1 + 2 ^ ((m + 3) + 1) *
      (2 * (z + 2 ^ (m + 1) * (2 * z + 1)^2) + 1)
    rw [pow_succ (2 : ℕ) (m + 1), pow_mul, hz,
      pow_succ (2 : ℕ) (m + 3), hp]
    ring

private theorem bxm_three_half (m : ℕ) :
    ¬ (3 : ℕ) ^ (2 ^ m) ≡ 1 [MOD 2 ^ (m + 3)] := by
  cases m with
  | zero => decide
  | succ m =>
    obtain ⟨z, hz⟩ := bxm_three_witness m
    have he : (3 : ℕ) ^ (2 ^ (m + 1)) =
        1 + 2 ^ (m + 3) + 2 ^ ((m + 3) + 1) * z := by
      rw [hz, pow_succ (2 : ℕ) (m + 3)]
      ring
    have hp : 1 < (2 : ℕ) ^ (m + 3) :=
      lt_of_lt_of_le (by decide : 1 < (2 : ℕ)^3)
        (Nat.pow_le_pow_right (by decide) (by omega))
    intro h
    change 3 ^ (2 ^ (m + 1)) ≡ 1 [MOD 2 ^ ((m + 3) + 1)] at h
    rw [he, Nat.add_modulus_mul_modEq_iff, pow_succ (2 : ℕ) (m + 3)] at h
    have hbad := h.eq_of_lt_of_lt (by omega) (by omega)
    omega

private theorem bxm_three_period (m n : ℕ) (h : 3 ^ n ≡ 1 [MOD 2 ^ (m + 2)]) :
    2 ^ m ∣ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    change 3 ^ n ≡ 1 [MOD 2 ^ (m + 3)] at h
    have hd : (2 : ℕ) ^ (m + 2) ∣ 2 ^ (m + 3) := ⟨2, pow_succ 2 (m + 2)⟩
    obtain ⟨k, hk⟩ := ih (h.of_dvd hd)
    by_cases he : 2 ∣ k
    · obtain ⟨v, hv⟩ := he
      exact ⟨v, by rw [hk, hv, pow_succ (2 : ℕ) m, Nat.mul_assoc]⟩
    have ho : k = 2 * (k / 2) + 1 := by omega
    obtain ⟨z, hz⟩ := bxm_three_witness m
    have hsq : (3 ^ (2 ^ m)) ^ 2 ≡ 1 [MOD 2 ^ (m + 3)] := by
      rw [← pow_mul, ← pow_succ (2 : ℕ) m, hz, Nat.add_modulus_mul_modEq_iff]
        <;> exact Nat.ModEq.rfl
    have hp := (hsq.pow (k / 2)).mul_right (3 ^ (2 ^ m))
    rw [one_pow, one_mul] at hp
    have heq : 3 ^ n ≡ 3 ^ (2 ^ m) [MOD 2 ^ (m + 3)] := by
      rw [hk, ho, pow_mul (3 : ℕ), pow_succ ((3 : ℕ) ^ (2 ^ m)) (2 * (k / 2)), pow_mul]
      exact hp
    exact (bxm_three_half m (heq.symm.trans h)).elim

/-- Equal powers modulo 2^(m+2) have exponents equal modulo 2^m. -/
theorem bxm_order_three {m i j : ℕ} (hij : i ≤ j)
    (h : 3 ^ i ≡ 3 ^ j [MOD 2 ^ (m + 2)]) : 2 ^ m ∣ j - i := by
  have he : 3 ^ i * 3 ^ (j - i) ≡ 3 ^ i * 1 [MOD 2 ^ (m + 2)] := by
    rw [← pow_add, Nat.add_sub_of_le hij, mul_one]
    exact h.symm
  have hc : Nat.Coprime (2 ^ (m + 2)) (3 ^ i) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact bxm_three_period _ _ (Nat.ModEq.cancel_left_of_coprime hc he)

/-- A coefficient with at most one factor of two costs at most one bit. -/
theorem bxm_order_scaled {m i j b : ℕ} (hij : i ≤ j) (hb : ¬ 4 ∣ b)
    (h : b * 3 ^ i ≡ b * 3 ^ j [MOD 2 ^ (m + 3)]) : 2 ^ m ∣ j - i := by
  apply bxm_order_three hij
  rw [pow_succ' (2 : ℕ) (m + 2)] at h
  by_cases he : 2 ∣ b
  · obtain ⟨a, rfl⟩ := he
    have ha : ¬ 2 ∣ a := by omega
    have hc : Nat.Coprime (2 ^ (m + 2)) a :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr ha).pow_left _
    rw [Nat.mul_assoc 2 a, Nat.mul_assoc 2 a] at h
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0) h)
  · have hc : Nat.Coprime (2 ^ (m + 2)) b :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left _
    exact Nat.ModEq.cancel_left_of_coprime hc (h.of_dvd (dvd_mul_left _ _))

/-- Each possible carry pattern determines at most one block count in
the entire interval [0,2L], including both endpoints. -/
theorem bxm_sparse_injective {L g b : ℕ} (hg : 2 ≤ g) (hb : ¬ 4 ∣ b)
    (hL : 2 * L < 2 ^ (2 * g - 3)) :
    Set.InjOn (fun i : ℕ => (b * 3 ^ i) % 4 ^ g) (Set.Iic (2 * L)) := by
  have hm : (4 : ℕ) ^ g = 2 ^ (2 * g - 3 + 3) := by
    rw [Nat.sub_add_cancel (by omega : 3 ≤ 2 * g), pow_mul] <;> rfl
  have ordered (i j : ℕ) (hj : j ≤ 2 * L) (hij : i ≤ j)
      (he : b * 3 ^ i ≡ b * 3 ^ j [MOD 4 ^ g]) : i = j := by
    rw [hm] at he
    have hd := bxm_order_scaled hij hb he
    by_contra hne
    have hp := Nat.le_of_dvd (show 0 < j - i by omega) hd
    omega
  intro i hi j hj he
  change i ≤ 2 * L at hi
  change j ≤ 2 * L at hj
  change b * 3 ^ i ≡ b * 3 ^ j [MOD 4 ^ g] at he
  rcases le_total i j with hij | hji
  · exact ordered i j hj hij he
  · exact (ordered j i hi hji he.symm).symm

end CollatzRS20
