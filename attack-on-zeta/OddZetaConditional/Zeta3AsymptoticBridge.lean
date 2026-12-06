import OddZetaConditional.Zeta3ErrorEnvelopeEdge
import OddZetaConditional.Zeta3AsymptoticSqueezeEdge

/-!
# Actual determinant limits from the two admitted asymptotic edges

The actual-root error envelope and the independent sequence squeeze are
connected here only after their prerequisite work checks passed on both
assigned native workers at source eb5d89e1f9e5a1e9c5839eae8377284dda61b26d.

The resulting statements concern the unchanged rational determinant
roots. They have no analytic premise, finite-certificate premise, or
arithmetic cofinality input. No irrationality conclusion is asserted.

PREPARED_SOURCE: native acceptance of this new bridge is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3AsymptoticBridge

open Filter
open scoped Topology
open Zeta3ErrorEnvelopeEdge (scaledError)

/-- The fourth-power normalized error of the actual roots tends to one. -/
theorem scaledError_tendsto :
    Tendsto scaledError atTop (𝓝 1) := by
  apply Zeta3AsymptoticSqueezeEdge.tendsto_one_of_deficit
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h := Zeta3ErrorEnvelopeEdge.scaledError_deficit_bounds n hn
  exact ⟨h.1.le, h.2.le⟩

/-- The actual, unscaled determinant approximation error tends to zero. -/
theorem actual_error_tendsto_zero :
    Tendsto (fun n : ℕ => oddZeta 1 - (determinantRoot 3 n : ℝ))
      atTop (𝓝 0) := by
  apply Zeta3AsymptoticSqueezeEdge.tendsto_zero_of_quartic_scaled_tendsto
  change Tendsto Zeta3ErrorEnvelopeEdge.scaledError atTop (𝓝 (1 : ℝ))
  exact scaledError_tendsto

/-- The unchanged rational determinant roots converge to the actual
zeta value after the canonical cast into the real numbers. -/
theorem determinantRoot_tendsto :
    Tendsto (fun n : ℕ => (determinantRoot 3 n : ℝ))
      atTop (𝓝 (oddZeta 1)) := by
  simpa using
    (tendsto_const_nhds (x := oddZeta 1)).sub actual_error_tendsto_zero

end AttackOnZeta.Zeta3AsymptoticBridge
