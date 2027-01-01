import CollatzMonks.CriticalResidue.Spine.Parity

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! The minimum is attained for every finite progression. -/

theorem ap_le (n : ℕ) : apCount 3 2 n ≤ n := by
  unfold apCount
  exact (card_filter_le _ _).trans_eq (card_range n)

theorem hits_le (n T : ℕ) : apHits T n ≤ apCount 3 2 n := by
  unfold apHits apCount
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hl, hitBy_eventual hh⟩

private theorem common_time (n : ℕ) :
    ∃ T : ℕ, ∀ i < n, reachesOne (3*i+2) → hitBy T (3*i+2) := by
  induction n with
  | zero => exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨T, ht⟩ := ih
    by_cases h : reachesOne (3*n+2)
    · obtain ⟨k, hk⟩ := h
      refine ⟨max T k, ?_⟩
      intro i hi he
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact hitBy_mono (le_max_left _ _) (ht i hl he)
      · exact ⟨k, le_max_right _ _, hk⟩
    · refine ⟨T, ?_⟩
      intro i hi he
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact ht i hl he
      · exact False.elim (h he)

theorem minimum_attained (n : ℕ) :
    IsLeast (Set.range (J n)) (leastMiss n) := by
  constructor
  · obtain ⟨T, ht⟩ := common_time n
    have eq : apHits T n = apCount 3 2 n := by
      refine le_antisymm (hits_le n T) ?_
      unfold apCount apHits
      apply card_le_card
      intro i hi
      obtain ⟨hl,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hl, ht i (mem_range.mp hl) hh⟩
    exact ⟨T, by rw [J, leastMiss, eq]⟩
  · rintro _ ⟨T, rfl⟩
    unfold leastMiss J
    have := hits_le n T
    omega

theorem leastMiss_eq (n : ℕ) :
    leastMiss n = n + count n - count (2*n) := by
  rw [leastMiss, count_split]
  omega

/-- The single Monks lane already follows from the inclusive density. -/
theorem lane32 {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hr := (hc.mul (hd.comp ht)).sub hd
  rw [show 2*δ - δ = δ by ring] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 2 * ((count (2*n) : ℝ) / ((2*n : ℕ) : ℝ)) - (count n : ℝ) / n =
    (apCount 3 2 n : ℝ) / n
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [count_split, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hne] <;> ring

theorem miss_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (leastMiss n : ℝ) / n) atTop (𝓝 (1 - δ)) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine (hc.sub (lane32 hd)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (1 : ℝ) - (apCount 3 2 n : ℝ) / n = (leastMiss n : ℝ) / n
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [leastMiss, Nat.cast_sub (ap_le n), sub_div, div_self hne]

theorem ordinary_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto ordinaryProduct atTop (𝓝 (product δ)) := by
  have hm := miss_limit hd
  unfold product
  unfold HasDensity at hd
  refine ((hd.pow 2).mul hm).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change ((count n : ℝ) / n)^2 * ((leastMiss n : ℝ) / n) = ordinaryProduct n
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold ordinaryProduct
  field_simp [hne] <;> ring

end
end CollatzMonks.CriticalResidue
