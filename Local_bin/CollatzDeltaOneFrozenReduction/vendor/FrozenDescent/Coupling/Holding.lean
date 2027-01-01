/- Adapted from Level.Descent.Coupling.Holding by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles
import Mathlib.NumberTheory.Multiplicity

/-!
# The credit for a common parity

Halve the coefficient difference and the offset together. If the offset
becomes odd first, the credit is the number of halvings. When the coefficient
difference becomes odd first or at the same time, add one more unit. The
second rule also handles an offset of zero.
-/

@[expose] public section

namespace Fuse

private theorem coeff_even (k : ℕ) : (3 ^ k - 1) % 2 = 0 := by
  have h : 3 ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℕ)))
  omega

/-- Apply the even-exponent lifting formula to twice the count gap. -/
private theorem coeff_bound {k : ℕ} (hk : 0 < k) (hK : k < 2 ^ 122) :
    ¬ (2 : ℕ) ^ 125 ∣ 3 ^ k - 1 := by
  have hn : k + k ≠ 0 := by omega
  have he : Even (k + k) := ⟨k, rfl⟩
  have hpow : 1 < (3 : ℕ) ^ (k + k) := one_lt_pow₀ (by norm_num) hn
  have hv : padicValNat 2 (k + k) < 123 := by
    by_contra! h
    have hd : (2 : ℕ) ^ 123 ∣ k + k := (padicValNat_dvd_iff_le hn).mpr h
    have := Nat.le_of_dvd (by omega : 0 < k + k) hd
    omega
  have hl := padicValNat.pow_two_sub_one (x := 3) (by norm_num) (by norm_num) hn he
  have h4 : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p := 2) 2
  have h2 : padicValNat 2 (3 - 1) = 1 := padicValNat.prime_pow (p := 2) 1
  rw [h4, h2] at hl
  intro hd
  have hh : (2 : ℕ) ^ 125 ∣ 3 ^ (k + k) - 1 := by
    have hfact : (3 : ℕ) ^ (k + k) - 1 = (3 ^ k - 1) * (3 ^ k + 1) := by
      rw [pow_add, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [hfact]
    exact dvd_mul_of_dvd_left hd _
  have := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpow)).mp hh
  omega

/-- Count common halvings, with an extra unit at the first odd coefficient. -/
def holdCredit : ℕ → ℕ → ℤ → ℕ
  | 0, _, _ => 1
  | t + 1, a, d =>
    if a % 2 = 0 then
      if d % 2 = 0 then holdCredit t (a / 2) (d / 2) + 1 else 0
    else 1

/-- The available 125 divisions strictly exceed the valuation of the
coefficient difference for every positive count gap below the cutoff. -/
def hold (k : ℕ) (d : ℤ) : ℕ :=
  if k = 0 then 0 else holdCredit 125 (3 ^ k - 1) d

private theorem half_bound {t a : ℕ} (ha : a % 2 = 0)
    (ht : ¬ (2 : ℕ) ^ (t + 1) ∣ a) : ¬ (2 : ℕ) ^ t ∣ a / 2 := by
  rintro ⟨b, hb⟩
  apply ht
  refine ⟨b, ?_⟩
  rw [pow_succ', mul_assoc, ← hb]
  omega

private theorem credit_le {t a : ℕ} (ht : ¬ (2 : ℕ) ^ t ∣ a) (d : ℤ) :
    holdCredit t a d ≤ t := by
  induction t generalizing a d with
  | zero => exact False.elim (ht (by simp))
  | succ t ih =>
    rw [holdCredit]
    by_cases ha : a % 2 = 0
    · rw [ite_eq_left ha]
      split
      · exact Nat.succ_le_succ (ih (half_bound ha ht) _)
      · exact Nat.zero_le _
    · rw [ite_eq_right ha]
      omega

private theorem credit_odd {t a : ℕ} (ht : ¬ (2 : ℕ) ^ t ∣ a) (ha : a % 2 = 0)
    {d : ℤ} (hd : d % 2 = 1) : holdCredit t a d = 0 := by
  cases t with
  | zero => exact False.elim (ht (by simp))
  | succ t => rw [holdCredit, ite_eq_left ha, ite_eq_right (by omega : d % 2 ≠ 0)]

private theorem credit_stop {t a : ℕ} (ha : a % 2 ≠ 0) (d : ℤ) :
    holdCredit t a d = 1 := by
  cases t with
  | zero => rfl
  | succ t => rw [holdCredit, ite_eq_right ha]

private theorem credit_step {t a : ℕ} (ha : a % 2 = 0)
    {d : ℤ} (hd : d % 2 = 0) :
    holdCredit (t + 1) a d = holdCredit t (a / 2) (d / 2) + 1 := by
  rw [holdCredit, ite_eq_left ha, ite_eq_left hd]

private theorem split_credit {t a : ℕ} (ht : ¬ (2 : ℕ) ^ t ∣ a) (ha : a % 2 = 0)
    {d u w : ℤ} (hu : 2 * u = d) (hw : 2 * w = 3 * d - (a : ℤ)) :
    holdCredit t a u + holdCredit t a w + 2 = 2 * holdCredit t a d := by
  induction t generalizing a d u w with
  | zero => exact False.elim (ht (by simp))
  | succ t ih =>
    have hd : d % 2 = 0 := by omega
    have hhalf : d / 2 = u := by omega
    have ht' := half_bound ha ht
    have hrel : w = 3 * u - ((a / 2 : ℕ) : ℤ) := by omega
    rw [credit_step ha hd, hhalf]
    by_cases h : a / 2 % 2 = 0
    · -- Both children have the same parity. Divide again if both are even.
      by_cases h0 : u % 2 = 0
      · have h1 : w % 2 = 0 := by omega
        have hs := ih ht' h (d := u) (u := u / 2) (w := w / 2) (by omega) (by omega)
        rw [credit_step ha h0, credit_step ha h1]
        omega
      · have h1 : u % 2 = 1 := by omega
        have h2 : w % 2 = 1 := by omega
        rw [credit_odd ht ha h1, credit_odd ht ha h2, credit_odd ht' h h1]
    · -- At the last division exactly one child is odd.
      rw [credit_stop h u]
      by_cases h0 : u % 2 = 0
      · have h1 : w % 2 = 1 := by omega
        rw [credit_step ha h0, credit_stop h, credit_odd ht ha h1]
      · have h1 : u % 2 = 1 := by omega
        have h2 : w % 2 = 0 := by omega
        rw [credit_odd ht ha h1, credit_step ha h2, credit_stop h]

theorem hold_bound {k : ℕ} (hk : 0 < k) (hK : k < 2 ^ 122) (d : ℤ) :
    hold k d ≤ 128 := by
  rw [hold, ite_eq_right hk.ne']
  exact (credit_le (coeff_bound hk hK) d).trans (show 125 ≤ 128 by norm_num)

theorem hold_odd {k : ℕ} (hk : 0 < k) (hK : k < 2 ^ 122)
    {d : ℤ} (hd : d % 2 = 1) : hold k d = 0 := by
  rw [hold, ite_eq_right hk.ne']
  exact credit_odd (coeff_bound hk hK) (coeff_even k) hd

theorem hold_children {k : ℕ} (hk : 0 < k) (hK : k < 2 ^ 122)
    {d u w : ℤ} (hu : 2 * u = d) (hw : 2 * w = 3 * d + 1 - 3 ^ k) :
    hold k u + hold k w + 2 = 2 * hold k d := by
  simp only [hold, ite_eq_right hk.ne']
  apply split_credit (coeff_bound hk hK) (coeff_even k) hu
  have hpos : 1 ≤ (3 : ℕ) ^ k := one_le_pow₀ (by norm_num)
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  omega

end Fuse

end
