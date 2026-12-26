import Spine.PeriodDensity
import Spine.TrialExistence

/-! A sector of zero boundary measure contributes no weighted trace mass. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem emptySector_mass_le {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b : ℝ} (hab : a < b) (h : (∫ x in a..b, diskDensity Γ x) = 0) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x) ^ 2) ≤ 0 := by
  have hc : IsCompact (Set.Icc a b) := isCompact_Icc
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (analyticOnNhd_trigEval p).continuous.pow 2
  obtain ⟨M, hM⟩ := (hc.image hg).bddAbove
  calc
    _ ≤ ∫ x in a..b, diskDensity Γ x * M := by
      refine intervalIntegral.integral_mono_on hab.le (diskDensity_mul_integrable hm hg a b)
        ((diskDensity_integrable hm a b).mul_const M) ?_
      intro x hx
      exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) (diskDensity_range Γ x).1
    _ = 0 := by rw [intervalIntegral.integral_mul_const, h, zero_mul]

end SteklovOdd
