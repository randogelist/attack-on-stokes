import OZDI_asym.NumericalDensity.Windows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Logarithmic averages over positive indices, normalized by log N. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.LogarithmicDensity

open Filter

def mean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 N, f i / (i : ℝ)) / Real.log N

theorem mean_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (N : ℕ) : 0 ≤ mean f N := by
  by_cases h : N = 0
  · subst N
    simp [mean]
  unfold mean
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => div_nonneg (hf i) (Nat.cast_nonneg _))
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)))

private theorem harmonic_step (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hlog
  have hsum : (n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 1 := by
    rw [← add_div, div_self hq.ne']
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hlog, hsum]

theorem harmonic_upper (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / i) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have he : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [he, Finset.sum_insert hn]
    linarith only [ih, harmonic_step N hN]

theorem mean_bdd {f : ℕ → ℝ} (hu : ∀ i, f i ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop (mean f) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine isBoundedUnder_of_eventually_le (a := (2 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1] with N hN hl
  change 1 ≤ Real.log (N : ℝ) at hl
  unfold mean
  apply (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / i :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hu i) (Nat.cast_nonneg _)
    _ ≤ 1 + Real.log N := harmonic_upper N hN
    _ ≤ _ := by linarith only [hl]

end Secondgen.Admission.OZDIAsym.LogarithmicDensity

end
