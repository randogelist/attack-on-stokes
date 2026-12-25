import Mathlib.Data.Nat.Fib.Basic

/-!
MO-428490 Fibonacci/Lucas pre-Lean bridge.
Static candidate only; not compiled by Leaner-04.
It identifies U_n(3) with F_(2n) and transfers native Fibonacci
strong divisibility to the c=3 Lucas-U sequence.
-/

namespace OMA.MO428490_Prelean_Fibonacci

/-- The natural Lucas-U sequence for trace parameter c=3. -/
def lucasU3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * lucasU3 (n + 1) - lucasU3 n

@[simp] theorem lucasU3_zero : lucasU3 0 = 0 := rfl
@[simp] theorem lucasU3_one : lucasU3 1 = 1 := rfl

theorem lucasU3_step (n : ℕ) :
    lucasU3 (n + 2) = 3 * lucasU3 (n + 1) - lucasU3 n := rfl

/-- Four-step recurrence for Fibonacci numbers. -/
theorem fib_four_step (n : ℕ) :
    Nat.fib (n + 4) = 3 * Nat.fib (n + 2) - Nat.fib n := by
  have h0 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := by
    simpa using (Nat.fib_add_two (n := n))
  have h1 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.fib_add_two (n := n+1))
  have h2 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.fib_add_two (n := n+2))
  omega

/-- Exact identification of Uₙ(3) with the even Fibonacci subsequence. -/
theorem lucasU3_eq_fib_even (n : ℕ) :
    lucasU3 n = Nat.fib (2*n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [lucasU3]
  | one =>
      norm_num [lucasU3]
  | more n h₁ h₂ =>
      rw [lucasU3_step, h₁, h₂]
      have h := fib_four_step (2*n)
      convert h using 1 <;> omega

/-- Scaling both gcd arguments by two scales their gcd by two. -/
theorem gcd_even_indices (m n : ℕ) :
    Nat.gcd (2*m) (2*n) = 2 * Nat.gcd m n := by
  simpa [Nat.mul_comm] using Nat.gcd_mul_left 2 m n

/-- Strong divisibility of the even Fibonacci subsequence. -/
theorem fib_even_strong_divisibility (m n : ℕ) :
    Nat.gcd (Nat.fib (2*m)) (Nat.fib (2*n)) =
      Nat.fib (2 * Nat.gcd m n) := by
  rw [← Nat.fib_gcd]
  rw [gcd_even_indices]

/-- Full strong divisibility for the c=3 Lucas-U sequence. -/
theorem lucasU3_strong_divisibility (m n : ℕ) :
    Nat.gcd (lucasU3 m) (lucasU3 n) = lucasU3 (Nat.gcd m n) := by
  rw [lucasU3_eq_fib_even, lucasU3_eq_fib_even,
    lucasU3_eq_fib_even, fib_even_strong_divisibility]

end OMA.MO428490_Prelean_Fibonacci
