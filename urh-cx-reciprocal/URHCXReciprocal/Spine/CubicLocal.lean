import Mathlib

/-!
# Local cubic reciprocal coefficients

At an active prime, C(X) = (1 - X^3) / (1 - X)^3.
The coefficient identity below uses integer subtraction, including at the
first four degrees. At every inactive or removed prime the local series is 1.
-/

set_option autoImplicit false

namespace URHCXSpine.Reciprocal

/-- Coefficient at X^v of the active local factor. -/
def localWeight (v : ℕ) : ℕ := if v = 0 then 1 else 3 * v

@[simp] theorem localWeight_zero : localWeight 0 = 1 := rfl

theorem localWeight_of_pos {v : ℕ} (hv : 0 < v) : localWeight v = 3 * v :=
  if_neg (ne_of_gt hv)

/-- Coefficient at X^n of X^k C(X), padded with zeros for n < k. -/
def localShift (n k : ℕ) : ℕ :=
  if k ≤ n then localWeight (n - k) else 0

/-- Coefficientwise equality (1 - X)^3 C(X) = 1 - X^3. -/
theorem localWeight_recurrence (n : ℕ) :
    (localWeight n : ℤ) - 3 * (localShift n 1 : ℤ) +
      3 * (localShift n 2 : ℤ) - (localShift n 3 : ℤ) =
    (if n = 0 then (1 : ℤ) else 0) - (if n = 3 then (1 : ℤ) else 0) := by
  by_cases h : n ≤ 3
  · interval_cases n <;> norm_num [localWeight, localShift]
  · simp only [localShift, if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      localWeight_of_pos (show 0 < n by omega),
      localWeight_of_pos (show 0 < n - 1 by omega),
      localWeight_of_pos (show 0 < n - 2 by omega),
      localWeight_of_pos (show 0 < n - 3 by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 3 by omega)]
    omega

/-- Twice the coefficient is bounded by twice the ternary divisor
coefficient at a prime power. Equality holds at v = 0, 1, 2. -/
theorem localWeight_bound (v : ℕ) :
    2 * localWeight v ≤ (v + 1) * (v + 2) := by
  by_cases h : v ≤ 1
  · interval_cases v <;> norm_num [localWeight]
  · rw [localWeight_of_pos (show 0 < v by omega)]
    have h₁ : (1 : ℤ) ≤ (v : ℤ) := by omega
    have h₂ : (2 : ℤ) ≤ (v : ℤ) := by omega
    have hz : (2 : ℤ) * (3 * (v : ℤ)) ≤ ((v : ℤ) + 1) * ((v : ℤ) + 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    exact_mod_cast hz

/-- Inactive primes, including 2 and 3, have only the constant term. -/
def inactiveWeight (v : ℕ) : ℕ := if v = 0 then 1 else 0

@[simp] theorem inactiveWeight_zero : inactiveWeight 0 = 1 := rfl

theorem inactiveWeight_of_pos {v : ℕ} (hv : 0 < v) : inactiveWeight v = 0 :=
  if_neg (ne_of_gt hv)

theorem inactiveWeight_bound (v : ℕ) :
    2 * inactiveWeight v ≤ (v + 1) * (v + 2) := by
  have h : inactiveWeight v ≤ localWeight v := by
    unfold inactiveWeight localWeight
    split <;> omega
  exact (Nat.mul_le_mul_left 2 h).trans (localWeight_bound v)

end URHCXSpine.Reciprocal
