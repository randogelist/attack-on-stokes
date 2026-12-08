import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E02: a scalar threshold for quadratic exponential decay

This standalone real-analysis edge supplies the finite threshold used to
compare quadratic exponential decay with the powers of a fixed positive
natural number. The threshold is chosen above `Real.log b / c` and above
zero.

Prepared for Lean 4.33 and Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Evidence: prepared source and static inspection only.
-/

set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.QuadraticDecay

/-- A positive exponent index past the logarithmic threshold makes the
product of a fixed positive base power and quadratic decay smaller than one. -/
theorem pow_mul_exp_neg_sq_lt_one (b c : ℝ) (k : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hlarge : Real.log b < c * (k : ℝ)) :
    b ^ k * Real.exp (-(c * (k : ℝ) ^ 2)) < 1 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmul := mul_lt_mul_of_pos_left hlarge hkR
  have hnegative : (k : ℝ) * Real.log b - c * (k : ℝ) ^ 2 < 0 := by
    nlinarith only [hmul]
  calc
    b ^ k * Real.exp (-(c * (k : ℝ) ^ 2)) =
        Real.exp ((k : ℝ) * Real.log b - c * (k : ℝ) ^ 2) := by
      rw [← Real.exp_log (pow_pos hb k), Real.log_pow, ← Real.exp_add] <;>
        congr 1 <;> ring
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative

/-- For each fixed positive natural base, every positive value bounded by
quadratic exponential decay eventually lies below the inverse base power. -/
theorem quadratic_decay_threshold (c : ℝ) (hc : 0 < c)
    (b : ℕ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ v : ℝ,
      0 < v → v ≤ Real.exp (-(c * (k : ℝ) ^ 2)) →
        |v| * (b : ℝ) ^ k < 1 := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (b : ℝ) / c)
  refine ⟨max N 1, ?_⟩
  intro k hk v hv hupper
  have hNk : N ≤ k := (le_max_left N 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
  have hNkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
  have hlarge : Real.log (b : ℝ) < c * (k : ℝ) := by
    have h := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hN hNkR)
    simpa only [mul_comm] using h
  calc
    |v| * (b : ℝ) ^ k = v * (b : ℝ) ^ k := by
      rw [abs_of_pos hv]
    _ ≤ Real.exp (-(c * (k : ℝ) ^ 2)) * (b : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hupper (pow_nonneg hbR.le k)
    _ < 1 := by
      simpa only [mul_comm] using
        pow_mul_exp_neg_sq_lt_one (b : ℝ) c k hbR
          (zero_lt_one.trans_le hk1) hlarge

end Zeta7Spine.QuadraticDecay
