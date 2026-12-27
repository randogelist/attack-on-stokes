import HLChan.Signed599.Spine.Base

/-! Long runs of indices and the dyadic widths selected by bit reversal. -/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Signed599

def Thick (P : ℕ → Prop) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ a : ℕ, 1 ≤ a ∧ ∀ j : ℕ, j < L → P (a + j)

/-- Every residue class contains arbitrarily late members of a thick set. -/
theorem thick_residue {P : ℕ → Prop} (hp : Thick P) (m r n : ℕ)
    (hm : 0 < m) (hr : r < m) :
    ∃ i : ℕ, 0 < i ∧ n ≤ i ∧ i % m = r ∧ P i := by
  obtain ⟨a, ha, hall⟩ := hp (n + 2 * m) (by omega)
  let q := (a + n) / m
  let i := m * (q + 1) + r
  have hsplit : (a + n) % m + m * q = a + n := Nat.mod_add_div (a + n) m
  have hrem := Nat.mod_lt (a + n) hm
  have hi : i = m * q + m + r := by
    unfold i
    rw [Nat.mul_succ]
  refine ⟨i, by omega, by omega, ?_, ?_⟩
  · have hd : m ∣ m * (q + 1) := ⟨q + 1, rfl⟩
    unfold i
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hr]
  · have h := hall (i - a) (by omega)
    rwa [show a + (i - a) = i by omega] at h

theorem reverseBits_lt (m n : ℕ) : reverseBits m n < 2 ^ m := by
  induction m generalizing n with
  | zero => simp [reverseBits]
  | succ m ih =>
    have h := ih (n / 2)
    rw [reverseBits, pow_succ]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | ho
    · rw [he, zero_mul]
      omega
    · rw [ho, one_mul]
      omega

theorem reverseBits_period (m n q : ℕ) :
    reverseBits m (n + 2 ^ m * q) = reverseBits m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    have h : n + 2 ^ (m + 1) * q = n + 2 * (2 ^ m * q) := by
      rw [pow_succ]
      ring
    rw [h]
    simp only [reverseBits]
    rw [show (n + 2 * (2 ^ m * q)) % 2 = n % 2 by omega,
      show (n + 2 * (2 ^ m * q)) / 2 = n / 2 + 2 ^ m * q by omega,
      ih (n / 2)]

theorem reverseBits_mod (m n : ℕ) :
    reverseBits m n = reverseBits m (n % 2 ^ m) := by
  have h := reverseBits_period m (n % 2 ^ m) (n / 2 ^ m)
  rwa [Nat.mod_add_div] at h

/-- Split the reversed word after the first m low bits of the original. -/
theorem reverseBits_split (m t n : ℕ) :
    reverseBits (m + t) n =
      reverseBits m n * 2 ^ t + reverseBits t (n / 2 ^ m) := by
  induction m generalizing n with
  | zero => simp [reverseBits]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [reverseBits]
    rw [ih (n / 2), Nat.div_div_eq_div_mul, pow_succ (2 : ℕ) m,
      Nat.mul_comm (2 ^ m) 2, pow_add (2 : ℕ) m t]
    ring

/-- The midpoint numerator lies strictly inside the dyadic cell.
The common denominator is 2^(i+1), so both endpoints are integral here. -/
theorem dyadic_location (m i r : ℕ) (hm : m ≤ i) (hr : i % 2 ^ m = r) :
    reverseBits m r * 2 ^ (i - m + 1) < numerator i ∧
    numerator i < (reverseBits m r + 1) * 2 ^ (i - m + 1) := by
  have hs := reverseBits_split m (i - m) i
  rw [Nat.add_sub_of_le hm, reverseBits_mod m i, hr] at hs
  have htail := reverseBits_lt (i - m) (i / 2 ^ m)
  have hlo : reverseBits m r * 2 ^ (i - m + 1) =
      2 * (reverseBits m r * 2 ^ (i - m)) := by
    rw [pow_succ]
    ring
  have hhi : (reverseBits m r + 1) * 2 ^ (i - m + 1) =
      2 * (reverseBits m r * 2 ^ (i - m)) + 2 * 2 ^ (i - m) := by
    rw [pow_succ]
    ring
  unfold numerator
  rw [hs, hlo, hhi]
  omega

theorem reverseBits_surj (m j : ℕ) (hj : j < 2 ^ m) :
    ∃ r : ℕ, r < 2 ^ m ∧ reverseBits m r = j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at hj
    have hj0 : j = 0 := by omega
    exact ⟨0, by simp, by simp [reverseBits, hj0]⟩
  | succ m ih =>
    rw [pow_succ] at hj
    by_cases h : j < 2 ^ m
    · obtain ⟨r, hr, he⟩ := ih j h
      refine ⟨2 * r, by rw [pow_succ]; omega, ?_⟩
      rw [reverseBits, show 2 * r % 2 = 0 by omega,
        show 2 * r / 2 = r by omega, he, zero_mul, zero_add]
    · obtain ⟨r, hr, he⟩ := ih (j - 2 ^ m) (by omega)
      refine ⟨2 * r + 1, by rw [pow_succ]; omega, ?_⟩
      rw [reverseBits, show (2 * r + 1) % 2 = 1 by omega,
        show (2 * r + 1) / 2 = r by omega, he, one_mul]
      omega

/-- Every dyadic cell is visited arbitrarily late along a thick set.
These are the strict inequalities for the width exponent after clearing
the denominator, so there is no ambiguity at the dyadic endpoints. -/
theorem thick_dyadic {P : ℕ → Prop} (hp : Thick P) (m j n : ℕ) (hj : j < 2 ^ m) :
    ∃ i : ℕ, 0 < i ∧ n ≤ i ∧ m ≤ i ∧ P i ∧
      j * 2 ^ (i - m + 1) < numerator i ∧
      numerator i < (j + 1) * 2 ^ (i - m + 1) := by
  obtain ⟨r, hr, he⟩ := reverseBits_surj m j hj
  obtain ⟨i, hi, hlate, hres, hP⟩ :=
    thick_residue hp (2 ^ m) r (max n m) (by positivity) hr
  have hm : m ≤ i := le_trans (le_max_right n m) hlate
  refine ⟨i, hi, le_trans (le_max_left n m) hlate, hm, hP, ?_⟩
  have hcell := dyadic_location m i r hm hres
  rwa [he] at hcell

end MasterPackage.HardyLittlewood.Signed599
