import Mathlib

/-!
# A telescoping bound for tails of polynomial phase errors

On the interval from p through q, replace every power in the denominator
by the smaller fixed power p^N. The reciprocal differences then telescope.
-/

open Filter
open scoped Topology

namespace BKQ

theorem telescoping_control (F : ℕ → ℝ) (N : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hf : Tendsto F atTop (𝓝 0))
    (hd : ∀ p : ℕ, 1 ≤ p →
      |F p - F (p + 1)| ≤ C * (1 / (p : ℝ) - 1 / ((p : ℝ) + 1)) / ((p : ℝ) + 1) ^ N)
    (p : ℕ) (hp : 1 ≤ p) :
    |F p| ≤ C * (1 / (p : ℝ)) / (p : ℝ) ^ N := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hfinite : ∀ q : ℕ, p ≤ q →
      |F p - F q| ≤ C * (1 / (p : ℝ) - 1 / (q : ℝ)) / (p : ℝ) ^ N := by
    intro q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q hpq ih =>
      have hpr : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      have hq0 := hp0.trans_le hpr
      have hrec : 0 ≤ 1 / (q : ℝ) - 1 / ((q : ℝ) + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hq0 (by linarith))
      have hpow : (p : ℝ) ^ N ≤ ((q : ℝ) + 1) ^ N :=
        pow_le_pow_left₀ hp0.le (by linarith) N
      have hstep := (hd q (hp.trans hpq)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hc hrec) (pow_pos hp0 N) hpow)
      calc
        |F p - F (q + 1)| ≤ |F p - F q| + |F q - F (q + 1)| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (F p - F q) (F q - F (q + 1))
        _ ≤ C * (1 / (p : ℝ) - 1 / (q : ℝ)) / (p : ℝ) ^ N +
            C * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) / (p : ℝ) ^ N :=
          add_le_add ih hstep
        _ = C * (1 / (p : ℝ) - 1 / ((q + 1 : ℕ) : ℝ)) / (p : ℝ) ^ N := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
  have hconst : Tendsto (fun _ : ℕ => F p) atTop (𝓝 (F p)) := tendsto_const_nhds
  have hlim : Tendsto (fun q => |F p - F q|) atTop (𝓝 |F p|) := by
    simpa only [Real.norm_eq_abs, sub_zero] using (hconst.sub hf).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p] with q hpq
  apply (hfinite q hpq).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc) (pow_nonneg hp0.le N)

end BKQ
