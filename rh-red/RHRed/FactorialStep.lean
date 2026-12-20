import New.Endgame.ShortAndEnough

/-!
An exact substitute for Data.heightPerRow_le.
The final lemma adapts New/Endgame/ShortAndEnough.lean, lines 48–71, in
the compact project by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. See the compact project's NOTICE and LICENSE (Apache 2.0).
The factorial input is replaced by a one-step logarithm bound.
-/

open Real

namespace RHRed.FactorialStep

private theorem log_step (x : ℝ) (hx : 0 < x) :
    1 ≤ (x + 1 / 2) * (log (x + 1) - log x) := by
  have he : 1 + 1 / x = (x + 1) / x := by field_simp <;> ring
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / x by positivity)
  rw [he, Real.log_div (show x + 1 ≠ 0 by positivity) hx.ne'] at h
  calc
    (1 : ℝ) = (x + 1 / 2) * (2 * (1 / x) / (1 / x + 2)) := by
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Retain the coefficient 1/2 of the logarithm in the original bound. -/
theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    log n.factorial ≤ n * log n - n + (1 + log n / 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (show (n : ℝ) + 1 ≠ 0 by positivity) hf.ne']
    linear_combination ih + log_step n hn'

end RHRed.FactorialStep

open Data Finset Module Parameters Submodule LevelPlaces.LevelForm
variable {P : Parameters}

theorem RHRed.FactorialStep.heightPerRow_le (D : Data P) : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget := by
  set w := (∑ τ, (D.nominalWeight τ).log) / D.f
  set G := (D.gProd * D.rootDisc / (2 * π)).log with hG
  have fac := RHRed.FactorialStep.log_factorial_le D.a
    (D.nat_le_of_hasLogBound : 1 ≤ D.a)
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + log D.a / 2) := by
    simp [jetSize, mainAsk, hG, bigOmega, log_div, log_mul, (HasLogBound.pos D).ne']
    bound
  -- the left side is `logLevelTarget`
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤
    log D.N := by grind [D.log_N_mem_window.1, logLevelTarget]
  calc D.heightPerRow = D.mainHeight - D.m * D.remainder + #_ *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * log D.N) := by
        simp [heightPerRow, mainHeight, remainder]
        ring
    _ ≤ D.mainHeight - D.m * D.remainder + #D.tops * (D.m * (_ + (1 + log D.a / 2)) -
        D.a * (_ - (G + _))) := by bound
    -- `m a (w + G)` cancels
    _ = _ + #D.tops * (D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB)) := by ring
    _ ≤ _ := add_le_add_right D.le_of_hasLogBound _

#print axioms RHRed.FactorialStep.log_factorial_le
#print axioms RHRed.FactorialStep.heightPerRow_le
