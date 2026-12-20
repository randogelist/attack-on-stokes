import AttackOnTPC.RHTPC.Spine.AnalyticInputs

/-! A positive integrated explicit-formula margin dominates every linear loss. -/

set_option autoImplicit false
open Filter

namespace AttackOnTPC.RHTPC

def ExplicitMargin : Prop :=
  _root_.RiemannHypothesis → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.sqrt n ≤ Real.log n * logSignal n

theorem margin_of_explicit (h : ExplicitMargin) : RHMargin := by
  intro hrh K hK
  obtain ⟨c, hc, hb⟩ := h hrh
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (div_pos hc hK)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hs
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [hb, eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with n hn hx h2
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have he := hY (n : ℝ) (hN.le.trans (Nat.cast_le.mpr hx))
  change ‖Real.log n‖ ≤ c / K * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at he
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div] at he
  have he' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hK).mp he) (Nat.cast_nonneg (α := ℝ) n)
  refine le_of_mul_le_mul_left ?_ hl
  linarith only [hn, he']

end AttackOnTPC.RHTPC
