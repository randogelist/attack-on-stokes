import Intermediate.ConcreteCore
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! E09 supplies the explicit side conditions for constant unit weights
and the cubic lacunary denominator. No other edge or bridge is imported. -/

open Filter Topology

namespace IrrationalityOperator.Intermediate

theorem E09_constant_one_growth :
    Tendsto (fun j : ℕ => Real.log (1 + (1 : ℝ)) / (3 : ℝ)^j)
      atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => ((3 : ℝ)⁻¹)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [inv_pow, div_eq_mul_inv, mul_zero] using
    hp.const_mul (Real.log (1 + (1 : ℝ)))

theorem E09_constant_one_cofinal : CofinalSupport (fun _ : ℕ => 1) := by
  intro n
  exact ⟨n, le_rfl, by norm_num⟩

theorem E09_ternary_denominator_pos (j : ℕ) :
    0 < lacunaryB 2 3 1 1 j := by
  unfold lacunaryB
  positivity

end IrrationalityOperator.Intermediate
