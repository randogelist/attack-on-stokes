import Spine.Bounds

namespace OddZetaTwoThirds

def exponent (N n : ℕ) := (2 * N + 1) * n / 2

private theorem le_two_pow_self (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ)^k := by positivity
    omega

/-- Choose a dyadic length large enough for both the estimates and the
prescribed common denominator. No bound on Q is assumed. -/
theorem dyadic_length {N : ℕ} (hN : 1 ≤ N) (r Q : ℕ) :
    ∃ n : ℕ, (∃ e : ℕ, n = 2^e) ∧ 2*N+1 ≤ n ∧
      100*r ≤ exponent N n ∧ Q ≤ 2 ^ exponent N n := by
  let e := 2*N + 1 + 100*r + Q
  let n : ℕ := 2^e
  have hn : 2*N + 1 + 100*r + Q ≤ n := le_two_pow_self e
  have hp : n ≤ exponent N n := by
    have hm : 2 * n ≤ (2 * N + 1) * n := Nat.mul_le_mul_right n (by omega)
    unfold exponent
    omega
  exact ⟨n, ⟨e, rfl⟩, by omega, by omega,
    le_trans (by omega : Q ≤ exponent N n) (le_two_pow_self _)⟩

theorem form_size {r p Q : ℕ} {v : ℝ} (hr : 16 ≤ r) (hp : 100 * r ≤ p)
    (hQ : Q ≤ 2^p) (hv : |v| ≤ 32 * (r : ℝ)^2 * Real.exp (-(p : ℝ))) :
    (Q : ℝ) * |v| < 1 := by
  have hQ' : (Q : ℝ) ≤ (2 : ℝ)^p := by exact_mod_cast hQ
  have ht := hv.trans_lt (exp_size_to_dyadic r p hr hp)
  calc
    (Q : ℝ) * |v| ≤ (2 : ℝ)^p * |v| := mul_le_mul_of_nonneg_right hQ' (abs_nonneg _)
    _ = |v| * (2 : ℝ)^p := mul_comm _ _
    _ < 1 := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^p)).mp ht

end OddZetaTwoThirds
