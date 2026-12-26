import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cone of nonnegative decreasing profiles on the unit interval.
Using continuous functions makes the endpoint evaluation unambiguous. -/

namespace SteklovOdd

open Set

def Falling (w : C(ℝ, ℝ)) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧ AntitoneOn w (Icc (0 : ℝ) 1)

noncomputable def moment (u : C(ℝ, ℝ)) : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∫ x in (0 : ℝ)..1, u x * w x
  map_add' v w := by
    change (∫ x in (0 : ℝ)..1, u x * (v x + w x)) = _
    simp only [mul_add]
    exact intervalIntegral.integral_add
      ((u.continuous.mul v.continuous).intervalIntegrable _ _)
      ((u.continuous.mul w.continuous).intervalIntegrable _ _)
  map_smul' c w := by
    change (∫ x in (0 : ℝ)..1, u x * (c * w x)) = c * ∫ x in (0 : ℝ)..1, u x * w x
    simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]

theorem moment_apply (u w : C(ℝ, ℝ)) :
    moment u w = ∫ x in (0 : ℝ)..1, u x * w x := rfl

theorem moment_comm (u w : C(ℝ, ℝ)) : moment u w = moment w u := by
  rw [moment_apply, moment_apply]
  simp only [mul_comm]

theorem moment_smul_left (r : ℝ) (u w : C(ℝ, ℝ)) :
    moment (r • u) w = r * moment u w := by
  rw [moment_comm, map_smul, smul_eq_mul, moment_comm]

end SteklovOdd
