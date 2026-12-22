import Mathlib

set_option autoImplicit false

namespace PrimeHarness

/-- Test the circular gap in both directions. The signed difference uses
Euclidean remainder, so negative representatives need no special treatment. -/
def pairGap (M : ℕ) (u v : ℤ) : Bool :=
  let r := (u - v) % (M : ℤ)
  decide (2 ≤ M ∧ (2 : ℤ) ≤ r ∧ r + 2 ≤ (M : ℤ))

/-- The two neighboring multiples of the modulus determine the minimum gap. -/
theorem pairGap_iff (M : ℕ) (u v : ℤ) :
    pairGap M u v = true ↔
      2 ≤ M ∧ ∀ k : ℤ, (2 : ℤ) ≤ |u - v - (M : ℤ) * k| := by
  let m : ℤ := M
  let x := u - v
  let q := x / m
  let r := x % m
  have hx : r + m * q = x := Int.emod_add_mul_ediv x m
  change decide (2 ≤ M ∧ (2 : ℤ) ≤ r ∧ r + 2 ≤ m) = true ↔
    2 ≤ M ∧ ∀ k : ℤ, (2 : ℤ) ≤ |x - m * k|
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hM, hlo, hhi⟩
    have hm : 0 ≤ m := Int.ofNat_nonneg M
    refine ⟨hM, ?_⟩
    intro k
    by_cases hk : k ≤ q
    · have hmul := mul_le_mul_of_nonneg_left hk hm
      refine le_trans ?_ (le_abs_self (x - m * k))
      linarith only [hx, hlo, hmul]
    · have hk' : q + 1 ≤ k := by omega
      have hmul := mul_le_mul_of_nonneg_left hk' hm
      rw [mul_add, mul_one] at hmul
      refine le_trans ?_ (neg_le_abs (x - m * k))
      linarith only [hx, hhi, hmul]
  · rintro ⟨hM, h⟩
    have hm : 0 < m := by
      change (0 : ℤ) < (M : ℤ)
      omega
    have hr : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hm)
    have hrm : r < m := Int.emod_lt_of_pos x hm
    have hlo := h q
    have hhi := h (q + 1)
    rw [show x - m * q = r by linarith only [hx], abs_of_nonneg hr] at hlo
    rw [mul_add, mul_one, show x - (m * q + m) = r - m by linarith only [hx],
        abs_of_nonpos (sub_nonpos.mpr hrm.le)] at hhi
    exact ⟨hM, hlo, by linarith only [hhi]⟩

end PrimeHarness
