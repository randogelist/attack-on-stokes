import CollatzMonks.CriticalResidue.Spine.Amplification
import CollatzDeltaOne.Prefix

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! Inclusive count identification against the project prefix theorem. -/
namespace Project

theorem step_iterate_eq_ordinary (k n : ℕ) :
    (step^[k]) n = CollatzDensity.ordinaryOrbit k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    calc
      (step^[k + 1]) n = (step^[k]) (step n) := rfl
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
      Nat.lt_succ_iff, reachesOne_iff_ordinary]
    change (1 ≤ n ∧ n ≤ N) ∧ CollatzDensity.OrdinaryTerminates n ↔
      n ≤ N ∧ 0 < n ∧ CollatzDensity.OrdinaryTerminates n
    exact ⟨fun ⟨⟨hl, hu⟩, ht⟩ => ⟨hu, hl, ht⟩,
      fun ⟨hu, hl, ht⟩ => ⟨⟨hl, hu⟩, ht⟩⟩
  unfold count
  rw [he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

theorem density_exists : ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ HasDensity δ := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.prefix_limit
  refine ⟨δ, hl, hu, ?_⟩
  simpa only [HasDensity, count_eq_prefix] using ht

end Project

end
end CollatzMonks.CriticalResidue
