import Spine.TraceMoments
import Spine.PeriodDensity

/-! Boundary pairings for the real upper trial family. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def massPair (Γ : Set ℝ) (p v : TrigPoly) : ℝ :=
  ∫ x in Γ, trigEval p x * trigEval v x

theorem massPair_self (Γ : Set ℝ) (p : TrigPoly) : massPair Γ p p = bdryL2 Γ p := by
  simp only [massPair, bdryL2, pow_two]

theorem massPair_comm (Γ : Set ℝ) (p v : TrigPoly) : massPair Γ p v = massPair Γ v p := by
  unfold massPair
  simp only [mul_comm (trigEval p _)]

/-- Reuse the weighted moment calculation with the second trace absorbed
into the density. No regularity of the boundary of Γ enters. -/
theorem massPair_sum {k : ℕ} {Γ : Set ℝ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (v : TrigPoly) :
    massPair Γ (∑ j, c j • u j) v = ∑ j, c j * massPair Γ (u j) v := by
  let ρ (x : ℝ) := diskDensity Γ x * trigEval v x
  have he (p : TrigPoly) :
      (∫ x in (0 : ℝ)..2 * Real.pi, ρ x * trigEval p x) = massPair Γ p v := by
    rw [massPair_comm]
    unfold ρ massPair
    simp only [mul_assoc]
    exact diskDensity_mul_integral hΓ hm (fun x => trigEval v x * trigEval p x)
  have hi : ∀ a b, IntervalIntegrable ρ volume a b :=
    trialColumn_integrable (diskDensity_integrable hm) v
  rw [← he, trialMoment_sum hi]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [he, mul_comm]

end SteklovOdd
