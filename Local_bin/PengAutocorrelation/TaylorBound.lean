import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# Taylor bound for the negative exponential

Every derivative of the exponential is at most one on the interval
from -u to zero. The Lagrange remainder is therefore bounded by the
absolute value of the first omitted term.
-/

noncomputable section
namespace Peng.Cert

/-- The first n terms of the Maclaurin expansion of exp(-u). -/
def trunc (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-u)^k / (k.factorial : ℝ)

private lemma taylor_eq_trunc (n : ℕ) {u : ℝ} (hu : 0 < u) :
    taylorWithinEval Real.exp n (Set.uIcc 0 (-u)) 0 (-u) = trunc (n+1) u := by
  have hd := uniqueDiffOn_uIcc (show (0:ℝ) ≠ -u from (neg_lt_zero.mpr hu).ne')
  rw [taylor_within_apply, trunc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hd Real.contDiff_exp.contDiffAt
    Set.left_mem_uIcc, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.exp_zero, sub_zero, smul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]

/-- Sharp first-omitted-term bound on the entire nonnegative half-line. -/
theorem trunc_error (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - trunc n u| ≤ u^n / (n.factorial : ℝ) := by
  cases n with
  | zero =>
    simpa [trunc, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  | succ n =>
    rcases hu.eq_or_lt with h | h
    · subst u
      have ht : trunc (n+1) 0 = 1 := by
        unfold trunc
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
        · simp
        · intro k _ hk
          simp [zero_pow hk]
      simp [ht]
    · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
        (f := Real.exp) (n := n) (show (0:ℝ) ≠ -u from (neg_lt_zero.mpr h).ne')
        Real.contDiff_exp.contDiffOn
      rw [Set.uIoo_of_ge (neg_nonpos.mpr h.le)] at hξ
      rw [← taylor_eq_trunc n h, hrem, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        sub_zero, abs_div, abs_mul, abs_of_pos (Real.exp_pos ξ), abs_pow, abs_neg,
        abs_of_nonneg h.le, abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg h.le _) (Real.exp_le_one_iff.mpr hξ.2.le))
        (Nat.cast_nonneg _)

set_option maxRecDepth 4096 in
private lemma trunc192_arithmetic :
    (49:ℝ)^192 / ((192:ℕ).factorial : ℝ) ≤ 1/(10:ℝ)^24 := by
  have hn : (49:ℕ)^192 * 10^24 ≤ (192:ℕ).factorial := by decide +kernel
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos 192) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hn

/-- Uniform error on the range of Gaussian arguments used by the certificate. -/
theorem trunc_192 (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 49) :
    |Real.exp (-u) - trunc 192 u| ≤ 1/(10:ℝ)^24 :=
  (trunc_error 192 hu).trans ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hu hu' 192) (Nat.cast_nonneg _)).trans trunc192_arithmetic)

end Peng.Cert
