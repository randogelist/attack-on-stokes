import Spine.Statement
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The periodic lift of the boundary indicator, using the same half-open
fundamental domain as the disk problem. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def diskDensity (Γ : Set ℝ) (x : ℝ) : ℝ :=
  Γ.indicator (fun _ => (1 : ℝ)) (toIcoMod Real.two_pi_pos 0 x)

theorem diskDensity_periodic (Γ : Set ℝ) :
    Function.Periodic (diskDensity Γ) (2 * Real.pi) := by
  intro x
  unfold diskDensity
  rw [toIcoMod_add_right]

theorem diskDensity_range (Γ : Set ℝ) (x : ℝ) :
    diskDensity Γ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : toIcoMod Real.two_pi_pos 0 x ∈ Γ <;> simp [diskDensity, hx]

theorem diskDensity_eqOn (Γ : Set ℝ) :
    Set.EqOn (diskDensity Γ) (Γ.indicator (fun _ => (1 : ℝ)))
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro x hx
  have h : toIcoMod Real.two_pi_pos 0 x = x :=
    (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hx)
  unfold diskDensity
  rw [h]

theorem diskDensity_integrable {Γ : Set ℝ} (hm : MeasurableSet Γ) (a b : ℝ) :
    IntervalIntegrable (diskDensity Γ) volume a b := by
  refine (diskDensity_periodic Γ).intervalIntegrable₀ Real.two_pi_pos.ne' ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le,
    integrableOn_congr_fun (diskDensity_eqOn Γ) measurableSet_Ico]
  have h : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le] at h
  exact h.indicator hm

theorem diskDensity_mul_integrable {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => diskDensity Γ x * g x) volume a b :=
  (diskDensity_integrable hm a b).mul_continuousOn hg.continuousOn

/-- This identity also holds for arbitrary real functions under the
convention for nonintegrable functions in the Bochner integral. -/
theorem diskDensity_mul_integral {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * g x) = ∫ x in Γ, g x := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have he : Set.EqOn (fun x => diskDensity Γ x * g x) (Γ.indicator g)
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro x hx
    change diskDensity Γ x * g x = Γ.indicator g x
    rw [diskDensity_eqOn Γ hx]
    by_cases h : x ∈ Γ <;> simp [h]
  rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_indicator hm,
    Set.inter_eq_self_of_subset_right hΓ]

theorem diskDensity_integral {Γ : Set ℝ} {α : ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α)) (hα : 0 < α) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x) = 2 * Real.pi * α := by
  simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos hα).le] using
    diskDensity_mul_integral hΓ hm (fun _ => (1 : ℝ))

theorem diskDensity_bdryL2 {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * (trigEval p x) ^ 2) =
      bdryL2 Γ p :=
  diskDensity_mul_integral hΓ hm (fun x => (trigEval p x) ^ 2)

end SteklovOdd
