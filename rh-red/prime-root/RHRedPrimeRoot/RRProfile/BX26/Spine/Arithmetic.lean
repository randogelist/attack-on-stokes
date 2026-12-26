import Mathlib

/-! R05 BX26. Exact integer reduction, independent of the analytic inputs. -/
set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

/- T5. The product includes the prime powers through the successive LCMs. -/

def prefixLCM : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (prefixLCM n) (n + 1)

def V : ℕ → ℕ
  | 0 => 1
  | n + 1 => V n * prefixLCM n

def IntegerTest (b : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → V (2 * j ^ 2) < b ^ (j ^ 3) * V (j ^ 2) ^ 4

def CenteredUpper : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    2 ^ (j ^ 3) * V (2 * j ^ 2) ^ 2 <
      2 ^ (10 * j ^ 2 - 16 + 2 * j ^ 3) * V (j ^ 2) ^ 8

def EventuallyOddFour : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → j % 2 = 1 →
    V (2 * j ^ 2) < 4 ^ (j ^ 3) * V (j ^ 2) ^ 4

theorem initial_values : V 4 = 12 ∧ V 8 = 217728000 := by decide

theorem base_minimal (b : ℕ) (hb : IntegerTest b) : 4 ≤ b := by
  have h := hb 2 le_rfl
  change V 8 < b ^ 8 * V 4 ^ 4 at h
  rw [initial_values.1, initial_values.2] at h
  by_contra hn
  have h3 : b ≤ 3 := by omega
  interval_cases b <;> norm_num at h

theorem exponent_bound (j : ℕ) (hj : 2 ≤ j) :
    10 * j ^ 2 - 16 + 2 * j ^ 3 ≤ 4 * j ^ 3 := by
  by_cases h4 : 4 ≤ j
  · have h : 10 * j ^ 2 ≤ 3 * j ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (j ^ 2) h4, Nat.zero_le (j ^ 2)]
    omega
  · interval_cases j <;> norm_num

private theorem scale_identity (a b : ℕ) :
    2 ^ (4 * a) * b ^ 8 = (4 ^ a * b ^ 4) ^ 2 := by
  rw [mul_pow, ← pow_mul, ← pow_mul, show 4 * a = 2 * (a * 2) by ring, pow_mul] <;> rfl

theorem centered_to_four (hu : CenteredUpper) : IntegerTest 4 := by
  intro j hj
  have he := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (exponent_bound j hj)
  have hc := (hu j hj).trans_le (Nat.mul_le_mul_right (V (j ^ 2) ^ 8) he)
  rw [scale_identity] at hc
  by_contra hn
  have hs := Nat.pow_le_pow_left (le_of_not_gt hn) 2
  have hp : 1 ≤ 2 ^ (j ^ 3) := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ (j ^ 3))
  have hm := Nat.mul_le_mul_right (V (2 * j ^ 2) ^ 2) hp
  rw [one_mul] at hm
  exact (not_lt_of_ge (hs.trans hm)) hc

theorem four_to_eventual (h : IntegerTest 4) : EventuallyOddFour :=
  ⟨2, fun j hj _ => h j hj⟩


theorem test_mono {a b : ℕ} (hab : a ≤ b) (ha : IntegerTest a) : IntegerTest b := by
  intro j hj
  exact (ha j hj).trans_le
    (Nat.mul_le_mul_right (V (j ^ 2) ^ 4) (Nat.pow_le_pow_left hab (j ^ 3)))

theorem base_classification (hu : CenteredUpper) (b : ℕ) :
    IntegerTest b ↔ 4 ≤ b :=
  ⟨base_minimal b, fun hb => test_mono hb (centered_to_four hu)⟩

theorem lcm_divides_iff (n m : ℕ) :
    prefixLCM n ∣ m ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → k ∣ m := by
  induction n with
  | zero =>
    constructor
    · intro _ k hk hkn
      omega
    · intro _
      exact one_dvd m
  | succ n ih =>
    rw [prefixLCM]
    have hl : Nat.lcm (prefixLCM n) (n + 1) ∣ m ↔
        prefixLCM n ∣ m ∧ n + 1 ∣ m :=
      ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left _ _) h,
        dvd_trans (Nat.dvd_lcm_right _ _) h⟩, fun h => Nat.lcm_dvd h.1 h.2⟩
    rw [hl, ih]
    constructor
    · rintro ⟨h, hs⟩ k hk hkn
      by_cases he : k = n + 1
      · subst k
        exact hs
      · exact h k hk (by omega)
    · intro h
      exact ⟨fun k hk hkn => h k hk (by omega), h (n + 1) (by omega) le_rfl⟩

theorem prefix_pos (n : ℕ) : 0 < prefixLCM n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

theorem V_pos (n : ℕ) : 0 < V n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (prefix_pos n)

theorem V_prod (n : ℕ) : V n = ∏ m ∈ Finset.range n, prefixLCM m := by
  induction n with
  | zero => simp [V]
  | succ n ih => rw [V, Finset.prod_range_succ, ih]

end RHRedPrimeRoot.RRProfile.BX26
