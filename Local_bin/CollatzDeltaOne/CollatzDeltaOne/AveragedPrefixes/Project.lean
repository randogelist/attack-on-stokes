import CollatzDeltaOne.Prefix
import CollatzDeltaOne.AveragedPrefixes.Core

/-!
The density supplied by the existing prefix theorem counts exactly the
same positive starting values as the main target, including the point N.
This bridge does not require either a shell estimate or a construction.
-/
namespace CollatzDeltaOne.AveragedPrefixes.Project

set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 3000000
open Filter Topology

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

/-- An independent route using the project's inclusive density theorem. -/
theorem of_band (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧
    (3 : ℝ) / 2^38053 ≤ δ ∧
    (5684690861546113563420720 : ℝ) / 10^14243 < δ ∧
    (1 : ℝ) / 2^47232 < δ ∧
    (∀ n : ℕ, 1 ≤ n → 3*(n+1) ≤ 2^38053 * count n) ∧
    (∀ n : ℕ, 1 ≤ n → 3*n+2 ≤ 2^38053 * apCount 3 2 n) ∧
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    9 * (1-δ) ≤ (2 : ℝ)^76106 * (δ^2 * (1-δ)) ∧
    (0 ≤ 1-δ ∧ 1-δ ≤ (2 : ℝ)^94464 * (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, _, _, hd⟩ := density_exists
  exact ⟨δ, hd, of_interval hi hd⟩

end CollatzDeltaOne.AveragedPrefixes.Project
