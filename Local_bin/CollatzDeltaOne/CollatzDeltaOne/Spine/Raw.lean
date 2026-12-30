import CollatzDeltaOne.Spine.Uniform

namespace CollatzDeltaOne.Inverse
set_option autoImplicit false

noncomputable def coeff (n : ℕ) : ℝ := (if n % 3 = 2 then 3 else 0) - 1

def Raw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → ∀ b c : ℕ,
    2 ^ m ≤ b → b ≤ c → c ≤ 2 ^ (m+1) → ∀ g : ℕ → Prop,
      |∑ n ∈ sample m b c g, coeff n| ≤ C * 2^m / ((m : ℝ) + 1)^3

theorem cube_le (m : ℕ) (hm : 4 ≤ m) : ((m : ℝ) + 1)^3 ≤ 8 * 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h₁ : (m:ℝ) + 1 + 1 ≤ (6/5)*((m:ℝ)+1) := by linarith
    rw [Nat.cast_succ, pow_succ (2:ℝ) m]
    calc
      _ ≤ ((6/5)*((m:ℝ)+1))^3 := pow_le_pow_left₀ (by positivity) h₁ _
      _ ≤ 2*((m:ℝ)+1)^3 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by linarith only [ih]

end CollatzDeltaOne.Inverse
