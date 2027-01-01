import CollatzMonks.CriticalResidue.Spine.ProjectDensity
import CollatzDeltaOne.PrimeTransfer.Progressions.Progression

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! The 4.33 project gives positive lower density on every fixed
progression. Equality of all progression limits is a separate premise. -/

theorem positive_on_progressions (u r : ℕ) (hu : 0 < u) :
    DensityCounts.PositiveLower (fun i => reachesOne (u*i + r)) := by
  refine DensityCounts.positiveLower_mono
    (CollatzDeltaOne.PrimeTransfer.Progressions.successes u r hu) ?_
  intro i hi
  exact (Project.reachesOne_iff_ordinary _).mpr
    ((CollatzDensity.terminates_iff_ordinary _).mp hi)

private theorem zero_misses : ¬ reachesOne 0 := by
  have hz : ∀ t : ℕ, step^[t] 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, show step 0 = 0 by rfl, ih]
  rintro ⟨t, h⟩
  exact Nat.zero_ne_one ((hz t).symm.trans h)

theorem ap_count_shift (n : ℕ) : apCount 1 0 (n+1) = count n := by
  have hh : (range (n+1)).filter (fun i => reachesOne (1*i+0)) =
      (Icc 1 n).filter reachesOne := by
    ext x
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc, one_mul, add_zero]
    constructor
    · rintro ⟨hu, hr⟩
      have ne : x ≠ 0 := by
        rintro rfl
        exact zero_misses hr
      exact ⟨⟨Nat.pos_of_ne_zero ne, hu⟩, hr⟩
    · exact fun ⟨⟨_, hu⟩, hr⟩ => ⟨hu, hr⟩
  exact congrArg Finset.card hh

theorem inclusive {δ : ℝ} (h : AllProgressions δ) : HasDensity δ := by
  have hs : Tendsto (fun n : ℕ => (count n : ℝ) / ((n : ℝ)+1)) atTop (𝓝 δ) := by
    simpa only [Function.comp_def, ap_count_shift, Nat.cast_add, Nat.cast_one] using
      (h 1 0 (by decide)).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add he)
  have hp := hs.mul ht
  rw [mul_one] at hp
  unfold HasDensity
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 < (n : ℝ) + 1 := by positivity
  change (count n : ℝ) / ((n : ℝ)+1) * (1 + (1 : ℝ) / n) = (count n : ℝ) / n
  field_simp [hn'.ne', hp'.ne'] <;> ring

theorem density_upper {δ : ℝ} (h : AllProgressions δ) : δ ≤ 1 := by
  refine le_of_tendsto (h 1 0 (by decide)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcard : apCount 1 0 n ≤ n := by
    unfold apCount
    exact (card_filter_le _ _).trans_eq (card_range n)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  rw [one_mul]
  exact_mod_cast hcard

end
end CollatzMonks.CriticalResidue
