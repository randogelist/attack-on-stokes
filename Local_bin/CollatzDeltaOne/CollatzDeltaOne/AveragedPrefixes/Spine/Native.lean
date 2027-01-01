import CollatzDeltaOne.AveragedPrefixes.Core
import CollatzDeltaOne.AveragedPrefixes.Spine.Moduli
import CollatzDeltaOne.PrimeTransfer.Prices.Unconditional

/-! Native 4.33 count conversion. Use the existing ordinary orbit and
the exclusive list cutoff X+1 only at this interface. -/
namespace CollatzDeltaOne.AveragedPrefixes
open Filter Topology
open CollatzDeltaOne.Positive.Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem native_iterate (t x : ℕ) :
    CollatzDensity.ordinaryOrbit t x = step^[t] x := by
  change CollatzDensity.ordinaryOrbit t x = CollatzDensity.C^[t] x
  induction t with
  | zero => rfl
  | succ t ih => rw [CollatzDensity.ordinaryOrbit, ih, Function.iterate_succ_apply']

theorem native_count (n : ℕ) :
    count n = DensityCounts.count (CollatzDensity.Predecessor 1) (n+1) := by
  classical
  have he : (Finset.Icc 1 n).filter reachesOne =
      (DensityCounts.members (CollatzDensity.Predecessor 1) (n+1)).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, DensityCounts.mem_members,
      Nat.lt_succ_iff, CollatzDensity.Predecessor, reachesOne, native_iterate]
    exact ⟨fun ⟨⟨hl,hu⟩,ht⟩ => ⟨hu,hl,ht⟩, fun ⟨hu,hl,ht⟩ => ⟨⟨hl,hu⟩,ht⟩⟩
  rw [count, he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

theorem native_floor_pos : 0 < ShortPaths.bound := by
  unfold ShortPaths.bound
  exact mul_pos (by norm_num) (CollatzDeltaOne.Positive.floorAt_pos _)

theorem native_density :
    ∃ δ : ℝ, HasDensity δ ∧ ShortPaths.bound ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ, hl, hu, ht⟩ := ShortPaths.density
  refine ⟨δ, ?_, hl, hu⟩
  unfold HasDensity
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (fun m : ℕ => (m : ℝ) / n) (native_count n).symm

/-- Positive density, two infinite families of progressions and the defect
test. This statement takes no interval or equidistribution hypotheses. -/
theorem unconditional :
    ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ ShortPaths.bound ≤ δ ∧ δ ≤ 1 ∧
    (∀ k : ℕ,
      Tendsto (fun n : ℕ => (apCount (2^(k+1)) (2^k) n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto (fun n : ℕ => (apCount (2^k*3) (2^k*2) n : ℝ) / n) atTop (𝓝 δ)) ∧
    (AllProgressions δ ↔ OddBalance) ∧
    Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) ∧
    (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
    (Tendsto ordinaryDefect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hd, hl, hu⟩ := native_density
  have hp := native_floor_pos.trans_le hl
  have ht : Tendsto ordinaryDefect atTop (𝓝 (δ^2 * (1-δ))) :=
    defect_tendsto (a := fun n => (count n : ℝ) / n)
      (r := fun n => (apCount 3 2 n : ℝ) / n) hd (ap32_limit hd)
  have he : δ^2 * (1-δ) = 0 ↔ δ = 1 := by
    constructor
    · intro hz
      have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne')
      exact (sub_eq_zero.mp hh).symm
    · intro h
      rw [h, sub_self, mul_zero]
  exact ⟨δ, hd, hp, hl, hu, two_families hd, all_iff_odd_balance hd, ht, he,
    zero_limit_iff ht he⟩

end CollatzDeltaOne.AveragedPrefixes
