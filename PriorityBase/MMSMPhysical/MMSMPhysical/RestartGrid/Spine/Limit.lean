import MMSMPhysical.RestartGrid.Spine.Marginal
import Mathlib.Data.Finset.Max

/-!
Sharp window probabilities and a necessary one-time charge tail.
The time at which the lower bound is realized can depend on the mesh.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MMSMPhysical.RestartGrid
open CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}
  (F : Flow i ν) (A : Atlas F) (M : Mild F)
  (μ : Measure (Data i)) [IsFiniteMeasure μ]

def scale {F : Flow i ν} (M : Mild F) : ℝ := 1 / (256 * M.K)

theorem scale_pos {F : Flow i ν} (M : Mild F) : 0 < scale M := by
  have hk := M.positive
  unfold scale
  positivity

theorem failure_eq (n : ℕ) :
    (F.evolution.survives n)ᶜ = ⋂ k : ℕ, flagged F (scale M) n k := by
  apply Subset.antisymm
  · exact subset_iInter fun k => failure_subset_of_bound F _ (mild_bound F M) n k
  · intro a ha hs
    obtain ⟨k, hk⟩ := (eventually_clear F (scale_pos M) n hs).exists
    exact hk (mem_iInter.mp ha k)

include A in
theorem window_le (n k : ℕ) :
    μ (F.evolution.survives n)ᶜ ≤ inside μ (flagged F (scale M) n k) :=
  le_inside μ ((A.graphs M.restart).measurable_survival n).compl
    (failure_subset_of_bound F _ (mild_bound F M) n k)

include A in
theorem window_limit (n : ℕ) :
    Tendsto (fun k => inside μ (flagged F (scale M) n k)) atTop
      (𝓝 (μ (F.evolution.survives n)ᶜ)) := by
  refine inside_limit μ ((A.graphs M.restart).measurable_survival n).compl
    (flagged F (scale M) n) (failure_subset_of_bound F _ (mild_bound F M) n) ?_
  intro a ha
  have h : a ∈ F.evolution.survives n := by
    by_contra hn
    exact ha hn
  exact eventually_clear F (scale_pos M) n h

include A in
theorem window_eq_inf (n : ℕ) :
    μ (F.evolution.survives n)ᶜ = ⨅ k, inside μ (flagged F (scale M) n k) := by
  refine le_antisymm (le_iInf (window_le F A M μ n)) ?_
  exact ge_of_tendsto' (window_limit F A M μ n)
    (fun k => iInf_le (fun l => inside μ (flagged F (scale M) n l)) k)

include A in
/-- If a window loses mass p, each mesh has a single active sample whose
charge tail has inner probability at least p divided by the number of samples. -/
theorem one_time_obstruction (n k : ℕ) :
    ∃ j ∈ Finset.range (k+1), μ (F.evolution.survives n)ᶜ ≤
      ((k+1 : ℕ) : ℝ≥0∞) * inside μ (alarm F (scale M) n k j) := by
  let f (j : ℕ) := inside μ (alarm F (scale M) n k j)
  have hn : (Finset.range (k+1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (k+1)) f hn
  refine ⟨j, hj, ?_⟩
  calc
    _ ≤ ∑ l ∈ Finset.range (k+1), f l :=
      marginal_bound F A M.restart μ (scale M) (mild_bound F M) n k
    _ ≤ ∑ _l ∈ Finset.range (k+1), f j := Finset.sum_le_sum hmax
    _ = ((k+1 : ℕ) : ℝ≥0∞) * f j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end MMSMPhysical.RestartGrid
end
