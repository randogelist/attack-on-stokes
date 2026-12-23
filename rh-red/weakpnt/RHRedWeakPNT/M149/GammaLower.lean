import RHRedWeakPNT.M149.ZeroFormula
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-! A lower bound for log π − Γ′(1) from sixteen harmonic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace GPArithmetic.M149

open Real Filter

private noncomputable def correctedHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n - (n : ℝ)⁻¹ / 2

/-- Apply log t ≤ sinh (log t) at t = (x+1)/x. -/
private theorem log_increment (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  have ht : 1 ≤ (x+1) / x := (one_le_div hx).mpr (by linarith)
  have he := Real.self_le_sinh_iff.mpr (Real.log_nonneg ht)
  rw [Real.sinh_log (by positivity), Real.log_div (by positivity) hx.ne'] at he
  refine he.trans_eq ?_
  rw [inv_div]
  field_simp
  <;> ring

private theorem corrected_step (n : ℕ) (hn : 0 < n) :
    correctedHarmonic n ≤ correctedHarmonic (n+1) := by
  unfold correctedHarmonic
  rw [harmonic_succ]
  push_cast
  linarith only [log_increment (n : ℝ) (by positivity)]

/-- The corrected expression increases toward Euler's constant.
It suffices to compare it to the uncorrected sequence before taking the limit. -/
private theorem euler_lower : 0.5768 ≤ Real.eulerMascheroniConstant := by
  have base : 0.5768 ≤ correctedHarmonic 16 := by
    have hh : (harmonic 16 : ℝ) = 2436559 / 720720 := by norm_num
    have hl : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    unfold correctedHarmonic
    rw [hh, Nat.cast_ofNat, hl]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine base.trans ?_
  apply ge_of_tendsto Real.tendsto_harmonic_sub_log
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  have h : correctedHarmonic 16 ≤ correctedHarmonic n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (corrected_step k (by omega))
  refine h.trans ?_
  unfold correctedHarmonic
  exact sub_le_self _ (by positivity)

/-- The tangent estimate for log at (25/8)/π avoids estimating exp. -/
private theorem log_pi_lower : 1.1445 ≤ log π := by
  have ht : ((5 : ℝ)^2 / 2^3) / π ≤ 0.9948 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d4]
  have he := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < ((5 : ℝ)^2 / 2^3) / π by positivity)
  have hl := he.trans (sub_le_sub ht (le_refl (1 : ℝ)))
  rw [Real.log_div (by positivity) Real.pi_pos.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith only [hl, Real.log_two_lt_d9, Real.log_five_gt_d9]

theorem gammaLower : 1.721 ≤ gammaConstant := by
  rw [gammaConstant, sub_eq_add_neg, ← Real.eulerMascheroniConstant_eq_neg_deriv]
  linarith only [euler_lower, log_pi_lower]

#print axioms gammaLower
end GPArithmetic.M149
