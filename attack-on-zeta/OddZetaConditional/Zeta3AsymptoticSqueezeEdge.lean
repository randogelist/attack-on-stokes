import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# An independent real-sequence asymptotic edge

This module contains only generic real-sequence limits. It imports no
determinant, zeta value, or analytic enclosure from the project. Its
interface can be connected to an actual error envelope after the two
prerequisite edges have been checked separately.

PREPARED_SOURCE: static preparation only; no native result is claimed
for this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3AsymptoticSqueezeEdge

open Filter
open scoped Topology

private theorem inverse_nat_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- An eventual one-sided deficit bounded by `6/n` forces convergence
to one. The assertion is independent of any particular error sequence. -/
theorem tendsto_one_of_deficit (f : ℕ → ℝ)
    (h : ∀ᶠ n in atTop,
      0 ≤ 1 - f n ∧ 1 - f n ≤ 6 / (n : ℝ)) :
    Tendsto f atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ => (6 : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (6 : ℝ))).mul inverse_nat_tendsto_zero
  have hdeficit : Tendsto (fun n => 1 - f n) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper
      (h.mono fun _ hn => hn.1) (h.mono fun _ hn => hn.2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdeficit

/-- A quartic-scaled error with finite limit one has unscaled limit
zero. The value of the sequence at zero is irrelevant. -/
theorem tendsto_zero_of_quartic_scaled_tendsto (e : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * e n) atTop (𝓝 1)) :
    Tendsto e atTop (𝓝 0) := by
  have hinv4 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ 4)
      atTop (𝓝 0) := by
    simpa using inverse_nat_tendsto_zero.pow 4
  have hproduct : Tendsto
      (fun n : ℕ => ((n : ℝ) ^ 4 * e n) * ((n : ℝ)⁻¹) ^ 4)
      atTop (𝓝 0) := by
    simpa using h.mul hinv4
  apply hproduct.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn0] <;> ring

end AttackOnZeta.Zeta3AsymptoticSqueezeEdge
