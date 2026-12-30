import FrontierArchive.Imports

/-!
A geometric form of the superdyadic odd-step budget.

The finite parameter inequality 6 * (q / sqrt 2)^p < 1 is an explicit
certificate condition.  This file proves its consequences, not a Collatz
arithmetic estimate establishing the parameter q for a root set.
-/

open Filter
open scoped Topology

namespace CollatzHalfHeight

private theorem unit_interval_pow_le_one {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : r ^ n ≤ 1 := by
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ n ih =>
      rw [pow_succ]
      calc
        r ^ n * r ≤ 1 * r := mul_le_mul_of_nonneg_right ih hr0
        _ ≤ 1 := by simpa only [one_mul] using hr1

theorem sqrt_rank_le_two_pow (R : ℕ) :
    Real.sqrt ((R : ℝ) + 1) ≤ (2 : ℝ) ^ R := by
  have hlinear : (R : ℝ) + 1 ≤ (2 : ℝ) ^ R := by
    induction R with
    | zero => norm_num
    | succ R ih =>
        rw [pow_succ]
        push_cast
        have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        nlinarith
  have hnonneg : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
  have hsquare := Real.sq_sqrt hnonneg
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hroot : Real.sqrt ((R : ℝ) + 1) ≤ (R : ℝ) + 1 := by
    nlinarith [sq_nonneg (Real.sqrt ((R : ℝ) + 1) - 1)]
  exact hroot.trans hlinear

theorem quotient_power_domination (r : ℝ) (L p : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ L ≤ (r ^ p) ^ (L / p) := by
  have hsplit : p * (L / p) + L % p = L := by
    simpa only [Nat.add_comm] using Nat.mod_add_div L p
  calc
    r ^ L = r ^ (p * (L / p) + L % p) := by rw [hsplit]
    _ = r ^ (p * (L / p)) * r ^ (L % p) := pow_add _ _ _
    _ ≤ r ^ (p * (L / p)) * 1 :=
      mul_le_mul_of_nonneg_left
        (unit_interval_pow_le_one hr0 hr1 (L % p)) (pow_nonneg hr0 _)
    _ = (r ^ p) ^ (L / p) := by rw [mul_one, pow_mul]

theorem budget_domination_ratio (r : ℝ) (L p : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (3 : ℝ) ^ (L / p) * Real.sqrt ((L / p : ℕ) + 1 : ℝ) * r ^ L ≤
      (6 * r ^ p) ^ (L / p) := by
  have hroot : Real.sqrt ((L / p : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (L / p) :=
    sqrt_rank_le_two_pow (L / p)
  have hfirst : (3 : ℝ) ^ (L / p) * Real.sqrt ((L / p : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) ^ (L / p) * (2 : ℝ) ^ (L / p) :=
    mul_le_mul_of_nonneg_left hroot (by positivity)
  calc
    (3 : ℝ) ^ (L / p) * Real.sqrt ((L / p : ℕ) + 1 : ℝ) * r ^ L ≤
        ((3 : ℝ) ^ (L / p) * (2 : ℝ) ^ (L / p)) *
          (r ^ p) ^ (L / p) :=
      mul_le_mul hfirst (quotient_power_domination r L p hr0 hr1)
        (pow_nonneg hr0 _) (by positivity)
    _ = (6 * r ^ p) ^ (L / p) := by
      rw [← mul_pow, ← mul_pow]
      norm_num

theorem budget_domination (q : ℝ) (L p : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ Real.sqrt 2) :
    (3 : ℝ) ^ (L / p) * Real.sqrt ((L / p : ℕ) + 1 : ℝ) *
        (q / Real.sqrt 2) ^ L ≤
      (6 * (q / Real.sqrt 2) ^ p) ^ (L / p) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  apply budget_domination_ratio
  · exact div_nonneg hq0 (le_of_lt hs)
  · apply (div_le_iff₀ hs).2
    simpa only [one_mul] using hq1

theorem nat_quotient_tendsto_atTop (p : ℕ) (hp : 0 < p) :
    Tendsto (fun L : ℕ => L / p) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * p)] with L hL
  exact (Nat.le_div_iff_mul_le hp).2 hL

theorem budget_tendsto_zero (q : ℝ) (p : ℕ) (X : ℕ → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ Real.sqrt 2) (hp : 0 < p)
    (hBudget : 6 * (q / Real.sqrt 2) ^ p < 1)
    (hX : Tendsto X atTop atTop) :
    Tendsto (fun j =>
      (3 : ℝ) ^ (X j / p) * Real.sqrt ((X j / p : ℕ) + 1 : ℝ) *
        (q / Real.sqrt 2) ^ X j) atTop (𝓝 0) := by
  have hr0 : (0 : ℝ) ≤ q / Real.sqrt 2 := by positivity
  have hGamma0 : (0 : ℝ) ≤ 6 * (q / Real.sqrt 2) ^ p := by positivity
  have hPower : Tendsto (fun R : ℕ =>
      (6 * (q / Real.sqrt 2) ^ p) ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hGamma0 hBudget
  have hQuotient : Tendsto (fun j => X j / p) atTop atTop :=
    (nat_quotient_tendsto_atTop p hp).comp hX
  have hUpper : Tendsto (fun j =>
      (6 * (q / Real.sqrt 2) ^ p) ^ (X j / p)) atTop (𝓝 0) :=
    hPower.comp hQuotient
  apply squeeze_zero _ _ hUpper
  · intro j
    positivity
  · intro j
    exact budget_domination q (X j) p hq0 hq1

end CollatzHalfHeight
