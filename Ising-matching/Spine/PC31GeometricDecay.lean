import Mathlib.Tactic
namespace IsingMatching
theorem PC31_CONTRACTION_ITERATE (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ n, u (n + L) ≤ c * u n) (r k : ℕ) :
    u (r + k * L) ≤ c ^ k * u r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    calc
      u (r + k * L + L) ≤ c * u (r + k * L) := h _
      _ ≤ c * (c ^ k * u r) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (k + 1) * u r := by rw [pow_succ]; ring

theorem PC31_GEOMETRIC_MAJORANT (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) : c^k * (1 + (k : ℝ)*(1-c)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : c * (1 + ((k : ℝ)+1)*(1-c)) ≤ 1 + (k : ℝ)*(1-c) := by
      have hn := mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity) (sq_nonneg (1-c))
      nlinarith
    calc
      _ = c^k * (c*(1+((k : ℝ)+1)*(1-c))) := by ring
      _ ≤ c^k*(1+(k : ℝ)*(1-c)) := mul_le_mul_of_nonneg_left h (pow_nonneg hc _)
      _ ≤ 1 := ih
end IsingMatching
