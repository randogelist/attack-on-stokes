import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter
open scoped Topology

namespace Secondgen.Admission

/-- Every exponential with a positive rate eventually bounds the sequence above. -/
def HasSubexponentialGrowth (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, u r ≤ Real.exp (ε * (r : ℝ))

theorem subexponentialGrowth_iff_log {u : ℕ → ℝ} (hu : ∀ r, 0 ≤ u r) :
    HasSubexponentialGrowth u ↔
      Tendsto (fun r : ℕ => Real.log (1 + u r) / (r : ℝ)) atTop (𝓝 0) := by
  have hpos (r : ℕ) : 0 < 1 + u r := add_pos_of_pos_of_nonneg zero_lt_one (hu r)
  have hcast : ∀ᶠ r : ℕ in atTop, 0 < (r : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)
  constructor
  · intro hg
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun r => lt_of_lt_of_le ha
        (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (hu r))) (Nat.cast_nonneg r))
    · intro ε hε
      have hhalf := half_pos hε
      have hbound : ∀ᶠ r : ℕ in atTop, Real.log 2 < ε / 2 * (r : ℝ) :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hhalf).eventually_gt_atTop (Real.log 2)
      filter_upwards [hg (ε / 2) hhalf, hbound, hcast] with r hr hlog hrpos
      apply (div_lt_iff₀ hrpos).mpr
      calc
        Real.log (1 + u r) ≤ Real.log (2 * Real.exp (ε / 2 * (r : ℝ))) := by
          apply Real.log_le_log (hpos r)
          rw [two_mul]
          exact add_le_add (Real.one_le_exp (mul_nonneg hhalf.le hrpos.le)) hr
        _ = Real.log 2 + ε / 2 * (r : ℝ) := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        _ < ε / 2 * (r : ℝ) + ε / 2 * (r : ℝ) := add_lt_add_of_lt_of_le hlog le_rfl
        _ = ε * (r : ℝ) := by rw [← add_mul, add_halves]
  · intro h ε hε
    filter_upwards [(tendsto_order.mp h).2 ε hε, hcast] with r hr hrpos
    have hlog := (div_lt_iff₀ hrpos).mp hr
    exact (le_add_of_nonneg_left zero_le_one).trans ((Real.log_le_iff_le_exp (hpos r)).mp hlog.le)

end Secondgen.Admission
