import AHVRCharacterCompletion
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! The ordinate, analytic multiplicity, and counting statistic for critical-line zeros. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- The point at ordinate `t` on the critical line. -/
def criticalPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem criticalPoint_im (t : ℝ) : (criticalPoint t).im = t := by
  simp [criticalPoint, Complex.mul_im]

theorem criticalPoint_continuous : Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

/-- Analytic multiplicity of the actual completed function on the line.
This is zero at every nonzero value of the completion. -/
def multiplicity (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ :=
  analyticOrderNatAt (Character.completion χ) (criticalPoint t)

theorem completion_analyticOn (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (Character.completion χ) univ :=
  fun z _ => (Character.completion_differentiable χ).analyticAt z

theorem completion_not_eqOn_zero (χ : DirichletCharacter ℂ q) :
    ¬ EqOn (Character.completion χ) 0 univ := by
  intro h
  exact Character.completion_one_ne_zero χ (h (mem_univ 1))

theorem completion_order_finite (χ : DirichletCharacter ℂ q) (z : ℂ) :
    analyticOrderAt (Character.completion χ) z ≠ ⊤ := by
  intro h
  apply completion_not_eqOn_zero χ
  exact (completion_analyticOn χ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp h)

theorem multiplicity_pos_iff (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 < multiplicity χ t ↔ Character.completion χ (criticalPoint t) = 0 := by
  change 0 < analyticOrderNatAt _ _ ↔ _
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro hz
    apply Nat.pos_of_ne_zero
    intro hzero
    have horder := ((Character.completion_differentiable χ).analyticAt
      (criticalPoint t)).analyticOrderAt_ne_zero.mpr hz
    apply horder
    rw [← Nat.cast_analyticOrderNatAt (completion_order_finite χ (criticalPoint t)), hzero] <;> simp

/-- Integral of a compactly supported real test against the multiplicity
counting measure of the critical-line zeros. -/
def zeroStatistic (χ : DirichletCharacter ℂ q) (f : C_c(ℝ, ℝ)) : ℝ :=
  ∑' t : ℝ, (multiplicity χ t : ℝ) * f t

end AHVR.PrimeReconstruction
