import Spine.SunRotate
import Spine.SunTrial

/-! Move the symmetric window about zero into one period. Oddness makes
the translated polynomial centered on the window about π. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sun_middle_subset {s : ℝ} (hπ : s < Real.pi) :
    Set.Ioo (Real.pi-s) (Real.pi+s) ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  intro x hx
  exact ⟨(sub_pos.mpr hπ).le.trans hx.1.le, hx.2.trans (by linarith only [hπ])⟩

theorem sun_middle_window {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    let Γ := Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α)
    Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2 * Real.pi * α) := by
  have hπ : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  refine ⟨sun_middle_subset hπ, measurableSet_Ioo, ?_⟩
  rw [Real.volume_Ioo, show Real.pi+Real.pi*α - (Real.pi-Real.pi*α) =
    2 * Real.pi * α by ring]

private theorem sun_window_translate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x in Set.Ioo (Real.pi-s) (Real.pi+s), f (x + -Real.pi)) =
      ∫ x in Set.Ioo (-s) s, f x := by
  have hu : Real.pi - s ≤ Real.pi + s := by linarith only [hs]
  have hv : -s ≤ s := by linarith only [hs]
  have h := intervalIntegral.integral_comp_add_right (a := Real.pi-s) (b := Real.pi+s)
    f (-Real.pi)
  rw [show Real.pi - s + -Real.pi = -s by ring, show Real.pi + s + -Real.pi = s by ring,
    intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hv,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at h
  exact h

theorem sun_odd_trial_lower {s : ℝ} (hs : 0 < s) (hπ : s < Real.pi) (p : TrigPoly)
    (ho : ∀ x : ℝ, trigEval p (-x) = -trigEval p x) :
    steklovEig 1 (Set.Ioo (Real.pi-s) (Real.pi+s)) *
      (∫ x in Set.Ioo (-s) s, (trigEval p x)^2) ≤ dirichletEnergy p := by
  obtain ⟨q, hq, he⟩ := sun_rotate_trial p (-Real.pi)
  have hv : 0 < volume (Set.Ioo (Real.pi-s) (Real.pi+s)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hs])
  have hz : (∫ x in Set.Ioo (Real.pi-s) (Real.pi+s), trigEval q x) = 0 := by
    simp only [hq]
    rw [sun_window_translate hs (trigEval p)]
    have h := intervalIntegral.integral_comp_neg (a := -s) (b := s) (trigEval p)
    simp only [neg_neg, ho, intervalIntegral.integral_neg] at h
    rw [intervalIntegral.integral_of_le (show -s ≤ s by linarith only [hs]),
      ← restrict_Ioo_eq_restrict_Ioc] at h
    linarith only [h]
  have hm : bdryL2 (Set.Ioo (Real.pi-s) (Real.pi+s)) q =
      ∫ x in Set.Ioo (-s) s, (trigEval p x)^2 := by
    simp only [bdryL2, hq]
    exact sun_window_translate hs (fun y => (trigEval p y)^2)
  have h := first_mul_mass_le (sun_middle_subset hπ) measurableSet_Ioo hv q hz
  rwa [hm, he] at h

#print axioms sun_middle_window
#print axioms sun_odd_trial_lower

end SteklovOdd
