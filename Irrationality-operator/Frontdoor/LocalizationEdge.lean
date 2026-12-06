import Frontdoor.DenominatorEdge
import Mathlib.Tactic.Linarith

/-!
# Localization from the initial integer residual

This finite arithmetic edge places any real value with FRONTDOOR's initial
residual in the required reciprocal interval. It uses no project axiom and
does not assume convergence, irrationality, or a family membership claim.

Static proof candidate; native verification is pending.
-/

namespace NumberTheory.Frontdoor

theorem located_of_initial_residual (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hres : 0 < (denom b 0 : ℝ) * x - (seed b : ℝ) ∧
      (denom b 0 : ℝ) * x - (seed b : ℝ) ≤ (2 / 9 : ℝ)) :
    x ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hq : (0 : ℝ) < (denom b 0 : ℝ) := denom_cast_positive b 0
  have hseed : (1 : ℝ) / ((b : ℝ) + 1) <
      (seed b : ℝ) / (denom b 0 : ℝ) := by
    rw [seed_fraction b hb]
    have hterm : (0 : ℝ) < 1 / ((b : ℝ)^3 + 1) := by positivity
    linarith
  have hprefix : (seed b : ℝ) / (denom b 0 : ℝ) < x := by
    apply (div_lt_iff₀ hq).2
    nlinarith only [hres.1]
  have hgap : (seed b : ℝ) + (2 / 9 : ℝ) <
      (denom b 0 : ℝ) / (b : ℝ) := by
    apply (lt_div_iff₀ hbpos).2
    rw [seed_cast b hb, denom_zero_cast b]
    nlinarith [sq_nonneg ((b : ℝ) - 2)]
  have hproduct : (denom b 0 : ℝ) * x <
      (denom b 0 : ℝ) / (b : ℝ) := by
    linarith only [hres.2, hgap]
  have hproduct' : (denom b 0 : ℝ) * x <
      (denom b 0 : ℝ) * (1 / (b : ℝ)) := by
    simpa only [div_eq_mul_inv, one_mul] using hproduct
  refine ⟨hseed.trans hprefix, ?_⟩
  by_contra hnot
  have hreverse : 1 / (b : ℝ) ≤ x := le_of_not_gt hnot
  have hscaled := mul_le_mul_of_nonneg_left hreverse hq.le
  exact (not_lt_of_ge hscaled) hproduct'

end NumberTheory.Frontdoor
