import MMSMPhysical.RestartGrid.Spine.Grid
import MMSMPhysical.RestartGrid.Spine.Inner

/-!
Use the measurable loss of survival between consecutive samples as
a subset of the alarm at the earlier time. No measurability of the
physical charge as a function of the initial datum is required.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace MMSMPhysical.RestartGrid

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}
  (F : Flow i ν) (A : CXCore.Atlas F) (hr : CXCore.CriticalRestart F)
  (μ : Measure (Data i)) [IsFiniteMeasure μ]

include A hr in
theorem marginal_bound (c : ℝ) (bound : RestartAt F c) (n k : ℕ) :
    μ (F.evolution.survives n)ᶜ ≤
      ∑ j ∈ Finset.range (k+1), inside μ (alarm F c n k j) := by
  let B (j : ℕ) := alive F ((j : ℝ) * step n k)
  have hm (j : ℕ) : MeasurableSet (B j) :=
    (open_alive F A hr ((j : ℝ) * step n k)).measurableSet
  have loss (j : ℕ) : μ (B j \ B (j+1)) ≤ inside μ (alarm F c n k j) :=
    le_inside μ ((hm j).inter (hm (j+1)).compl) (loss_subset_alarm F c bound n k j)
  have cumulative (r : ℕ) :
      μ (B r)ᶜ ≤ ∑ j ∈ Finset.range r, inside μ (alarm F c n k j) := by
    induction r with
    | zero =>
      have hzero : B 0 = univ := by
        apply alive_nonpos
        simp
      simp only [hzero, compl_univ, measure_empty, Finset.sum_range_zero, le_refl]
    | succ r ih =>
      have hsub : (B (r+1))ᶜ ⊆ (B r)ᶜ ∪ (B r \ B (r+1)) := by
        intro a ha
        by_cases h : a ∈ B r
        · exact Or.inr ⟨h, ha⟩
        · exact Or.inl h
      rw [Finset.sum_range_succ]
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add ih (loss r)))
  have hend := cumulative (k+1)
  dsimp only [B, alive] at hend
  rw [step_mul, ENNReal.ofReal_natCast] at hend
  exact hend

end MMSMPhysical.RestartGrid
end
