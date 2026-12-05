import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.QuarterGap

/-- All composite von Mangoldt values lie below the half-log threshold.
This includes proper prime powers and non-prime-powers. -/
theorem composite_vonMangoldt_le_half_log {n : ℕ}
    (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) / 2 := by
  by_cases hpow : IsPrimePow n
  · obtain ⟨p, k, hprime, hk, hEq⟩ := (isPrimePow_nat_iff n).mp hpow
    subst n
    have hk2 : 2 ≤ k := by
      by_contra hbad
      have hk1 : k = 1 := by omega
      exact hp (by simpa [hk1] using hprime)
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hprime, Nat.cast_pow, Real.log_pow]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hm := mul_le_mul_of_nonneg_right hkR hprime.log_pos.le
    linarith
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    linarith

theorem prime_iff_half_log_lt {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ Real.log (n : ℝ) / 2 < ArithmeticFunction.vonMangoldt n := by
  constructor
  · intro hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    linarith [hp.log_pos]
  · intro h
    by_contra hp
    exact (not_lt_of_ge (composite_vonMangoldt_le_half_log hn hp)) h

/-- Normalized arithmetic spectral classes, without a prime indicator. -/
def ratio (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)

theorem ratio_eq_one_of_prime {n : ℕ} (hp : n.Prime) : ratio n = 1 := by
  unfold ratio
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hp.log_pos.ne']

theorem prime_iff_half_lt_ratio {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ (1 / 2 : ℝ) < ratio n := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold ratio
  rw [lt_div_iff₀ hlog]
  constructor
  · intro hp
    have h := (prime_iff_half_log_lt hn).mp hp
    linarith
  · intro h
    apply (prime_iff_half_log_lt hn).mpr
    linarith

/-- The two inequalities define one strict quarter-gap margin.
No primality indicator appears in this readout. -/
def score (r d : ℝ) : ℝ := min (r - 3 / 4) (1 / 4 - |d|)

theorem score_pos_iff {n : ℕ} (hn : 2 ≤ n) (r d : ℝ)
    (h : r - d = ratio n) :
    0 < score r d ↔ n.Prime ∧ |d| < 1 / 4 := by
  unfold score
  rw [lt_min_iff]
  constructor
  · rintro ⟨hr, hd⟩
    have herr : |d| < 1 / 4 := by linarith
    have hup := (abs_lt.mp herr).2
    have hprime : n.Prime :=
      (prime_iff_half_lt_ratio hn).mpr (by linarith)
    exact ⟨hprime, herr⟩
  · rintro ⟨hp, hd⟩
    have hone := ratio_eq_one_of_prime hp
    have hlo := (abs_lt.mp hd).1
    exact ⟨by linarith, by linarith⟩

/-- If only positive overestimation error is bounded, the other error
direction does not compromise soundness of a positive primality certificate. -/
theorem prime_of_one_sided_quarter {n : ℕ} (hn : 2 ≤ n)
    (r d : ℝ) (h : r - d = ratio n)
    (hr : 3 / 4 < r) (hd : d ≤ 1 / 4) : n.Prime :=
  (prime_iff_half_lt_ratio hn).mpr (by linarith)

/-- The midpoint decision cannot distinguish exact ratios 1 and 1/2 at
the closed quarter error radius. -/
theorem quarter_boundary_collision :
    ∃ r : ℝ, |r - 1| = 1 / 4 ∧ |r - 1 / 2| = 1 / 4 := by
  exact ⟨3 / 4, by norm_num, by norm_num⟩

end AttackOnTPC.QuarterGap
