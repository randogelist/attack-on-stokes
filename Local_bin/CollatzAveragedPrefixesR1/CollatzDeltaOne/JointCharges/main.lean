import CollatzDeltaOne.JointCharges.Core
import CollatzDeltaOne.JointCharges.Spine.Interval
import CollatzDeltaOne.JointCharges.Spine.Progressions
import CollatzDeltaOne.JointCharges.Spine.Residue

/-!
The primary path uses the ordinary hitting set. It makes no assumption
on a clock law or on the existence of project route certificates.
-/
namespace CollatzDeltaOne.JointCharges
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem bounds {δ : ℝ} (hd : HasDensity δ) :
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (1 : ℝ) / 2^38052 < δ ∧
    (2803024747825873177827174 : ℝ) / 10^14345 < δ ∧
    (1 : ℝ) / 2^47572 < δ := by
  exact of_interval interval_bound hd

/-- A common density for positive starts and every fixed arithmetic
progression, together with the JointCharges quote and a stronger floor. -/
theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (1 : ℝ) / 2^38052 < δ ∧
      (2803024747825873177827174 : ℝ) / 10^14345 < δ ∧
      (1 : ℝ) / 2^47572 < δ := by
  obtain ⟨δ, ha⟩ := progression_density
  have hd := inclusive ha
  exact ⟨δ, hd, ha, upper ha, bounds hd⟩

/-- The limit can vanish only at the unit root. -/
theorem positiveRoot {δ : ℝ} (hd : HasDensity δ) :
    δ^2 * (1 - δ) = 0 ↔ δ = 1 := by
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) (floor_le hd)
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hp.ne'), sub_eq_zero, eq_comm]

open Filter Topology

theorem finite_progression (n : ℕ) (hn : 1 ≤ n) :
    3 * (2*n+1) ≤ 2 * (2^38053 * apCount 3 2 n) :=
  progression_lower (K := 2^38053) (by decide +kernel) interval_bound n hn

theorem quantitative {δ : ℝ} (ha : AllProgressions δ) :
    δ^2 * (1-δ) ≤ 1-δ ∧ 1-δ ≤ (δ^2 * (1-δ)) / ((3 : ℝ) / 2^38053)^2 :=
  defect_control (by positivity) (floor_le (inclusive ha)) (upper ha)

/-- WX02 as an equivalence. The vanishing limit remains a separate problem. -/
theorem criterion {δ : ℝ} (ha : AllProgressions δ) :
    Tendsto defectAt atTop (𝓝 0) ↔ δ = 1 := by
  rw [← positiveRoot (inclusive ha)]
  constructor
  · intro h
    exact tendsto_nhds_unique (defect_limit ha) h
  · intro h
    have hl := defect_limit ha
    rw [h] at hl
    exact hl

end CollatzDeltaOne.JointCharges
