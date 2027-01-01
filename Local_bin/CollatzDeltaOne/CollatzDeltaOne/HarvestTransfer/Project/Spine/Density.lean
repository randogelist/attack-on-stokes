import CollatzDeltaOne.Spine.Statement
import CollatzDeltaOne.HarvestTransfer.Spine.Constants

/-!
The project counts members below an exclusive cutoff. HarvestTransfer
uses the positive integers through N. Identify the two counts before
transporting the project limit, leaving its lower bound symbolic.
-/
namespace CollatzDeltaOne.HarvestTransfer.Project
open Filter Topology
set_option autoImplicit false

theorem step_iterate_eq_ordinary (k n : ℕ) :
    step^[k] n = CollatzDensity.ordinaryOrbit k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    calc
      step^[k + 1] n = step^[k] (step n) := rfl
      _ = CollatzDensity.ordinaryOrbit k (step n) := ih _
      _ = CollatzDensity.ordinaryOrbit (k + 1) n :=
        (CollatzDensity.ordinaryOrbit_add k 1 n).symm

theorem reachesOne_iff_ordinary (n : ℕ) :
    reachesOne n ↔ CollatzDensity.OrdinaryTerminates n := by
  simp only [reachesOne, CollatzDensity.OrdinaryTerminates, step_iterate_eq_ordinary]

theorem count_eq_prefix (N : ℕ) :
    count N = DensityCounts.count (CollatzDensity.Predecessor 1) (N + 1) := by
  classical
  have he : (Finset.Icc 1 N).filter reachesOne =
      (DensityCounts.members (CollatzDensity.Predecessor 1) (N + 1)).toFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, DensityCounts.mem_members,
      Nat.lt_add_one_iff, reachesOne_iff_ordinary]
    change (1 ≤ n ∧ n ≤ N) ∧ CollatzDensity.OrdinaryTerminates n ↔
      n ≤ N ∧ 0 < n ∧ CollatzDensity.OrdinaryTerminates n
    exact ⟨fun ⟨⟨hl, hu⟩, ht⟩ => ⟨hu, hl, ht⟩,
      fun ⟨hu, hl, ht⟩ => ⟨⟨hl, hu⟩, ht⟩⟩
  unfold count
  rw [he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

theorem hasDensity_of_share {δ : ℝ}
    (h : Tendsto CollatzDeltaOne.share atTop (𝓝 δ)) : HasDensity δ := by
  unfold HasDensity
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / n =
    (count n : ℝ) / n
  rw [count_eq_prefix n]

end CollatzDeltaOne.HarvestTransfer.Project
