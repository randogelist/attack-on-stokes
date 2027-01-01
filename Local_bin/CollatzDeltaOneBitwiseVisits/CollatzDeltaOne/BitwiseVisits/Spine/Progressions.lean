import BitwiseAP.Density.Dilation
import CollatzDeltaOne.Prefix
import CollatzDeltaOne.BitwiseVisits.Spine.Inclusive

/-!
The project supplies the ordinary density. The passage to progressions
adapts Rahil Banthia's Density.Limit and Density.Main (Apache-2.0).
See THIRD_PARTY/BitwiseAP.txt. The inclusive count is aligned before
changing the denominator.
-/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology BitwiseAP.Descent
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem iterate_eq_ordinary (k n : ℕ) :
    step^[k] n = CollatzDensity.ordinaryOrbit k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    calc
      step^[k + 1] n = step^[k] (step n) := rfl
      _ = CollatzDensity.ordinaryOrbit k (step n) := ih _
      _ = CollatzDensity.ordinaryOrbit (k + 1) n :=
        (CollatzDensity.ordinaryOrbit_add k 1 n).symm

private theorem reaches_ordinary (x : ℕ) :
    reachesOne x ↔ CollatzDensity.OrdinaryTerminates x := by
  simp only [reachesOne, CollatzDensity.OrdinaryTerminates, iterate_eq_ordinary]

private theorem reaches_stable : Stable reachesOne := by
  intro x _
  rw [reaches_ordinary, reaches_ordinary, ← CollatzDensity.terminates_iff_ordinary,
    ← CollatzDensity.terminates_iff_ordinary]
  have h : CollatzAP.Meets x (BitwiseAP.Fuse.short x) := CollatzAP.meets_orbit 1 x
  exact ⟨CollatzAP.terminates_of_meets h, CollatzAP.terminates_of_meets (CollatzAP.meets_symm h)⟩

private theorem count_eq_project (n : ℕ) :
    count n = DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) := by
  have he : (Icc 1 n).filter reachesOne =
      (DensityCounts.members (CollatzDensity.Predecessor 1) (n + 1)).toFinset := by
    ext x
    rw [mem_filter, mem_Icc, List.mem_toFinset, DensityCounts.mem_members,
      Nat.lt_succ_iff, reaches_ordinary]
    change (1 ≤ x ∧ x ≤ n) ∧ CollatzDensity.OrdinaryTerminates x ↔
      x ≤ n ∧ 0 < x ∧ CollatzDensity.OrdinaryTerminates x
    exact ⟨fun ⟨⟨hl,hu⟩,ht⟩ => ⟨hu,hl,ht⟩,
      fun ⟨hu,hl,ht⟩ => ⟨⟨hl,hu⟩,ht⟩⟩
  unfold count
  rw [he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

private theorem progression_eq_ap (u r n : ℕ) :
    progression reachesOne u r n = (apCount u r n : ℝ) := by
  have h (i : ℕ) : lamp reachesOne (u*i+r) =
      if reachesOne (u*i+r) then (1:ℝ) else 0 := rfl
  simp only [progression, apCount, h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem average_of_inclusive {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (average reachesOne) atTop (𝓝 δ) := by
  have ht : Tendsto (fun n : ℕ => 1 + (1:ℝ) / n) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add he)
  unfold HasDensity at hd
  have hp := hd.div ht one_ne_zero
  rw [div_one] at hp
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : tally reachesOne (n+1) = (count n : ℝ) := by
    rw [← ap_count_shift, ← progression_eq_ap]
    simp only [tally, progression, one_mul, add_zero]
  change ((count n : ℝ) / n) / (1 + (1:ℝ) / n) = average reachesOne (n+1)
  rw [average, he, Nat.cast_add, Nat.cast_one]
  field_simp [hn'.ne'] <;> ring

/-- All fixed residue classes have the same limit as the inclusive count. -/
theorem progressions_of_density {δ : ℝ} (hd : HasDensity δ) : AllProgressions δ := by
  intro u r hr
  have hu : 0 < u := by omega
  have h := (progression_error reaches_stable hr).ratio.div_const (u:ℝ)
  rw [zero_div] at h
  have hm : Tendsto (fun n => u*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hu) tendsto_id
  have ht := h.add ((average_of_inclusive hd).comp hm)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, average, Nat.cast_mul, progression_eq_ap]
  field_simp <;> ring

theorem progression_density : ∃ δ : ℝ, AllProgressions δ := by
  obtain ⟨δ,_,_,hp⟩ := CollatzDeltaOne.prefix_limit
  refine ⟨δ, progressions_of_density ?_⟩
  simpa only [HasDensity, count_eq_project] using hp

end
end CollatzDeltaOne.BitwiseVisits
