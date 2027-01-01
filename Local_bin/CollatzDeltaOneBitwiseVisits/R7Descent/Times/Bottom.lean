-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.Results
public import R7Descent.Base.Tail

/-! A single counterexample would lower the limiting proportion on every progression. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology CollatzPosDens.Level.FixedTime

variable {F : ℕ → Prop} {p : ℝ} {L M b : ℕ}

theorem bottom_weight (h : Gate.Floor M L) (hb : CollatzLocal.Passage.Bottom b)
    (hf : ∀ y, Odd y → Gate.Minimum b y → F y)
    (ht : Tendsto (average F) atTop (𝓝 p)) : 1 ≤ L * (b : ℝ) * p := by
  have hv := ht.const_mul ((L : ℝ) * b)
  apply ge_of_tendsto hv
  filter_upwards [eventually_ge_atTop (M * b), eventually_gt_atTop (0 : ℕ)] with N hn hp
  obtain ⟨A, ha, he, hc⟩ := h hb hn
  have hm : (A.card : ℝ) ≤ tally F N := by
    have eh (y : ℕ) (hy : y ∈ A) : lamp F y = 1 :=
      ite_eq_left (hf y (Gate.mem_band.mp (ha hy)).2.2 (he y hy))
    have et : ∑ y ∈ A, lamp F y = (A.card : ℝ) := by
      rw [sum_congr rfl eh, sum_const, nsmul_eq_mul, mul_one]
    rw [← et]
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_range.mpr (Gate.mem_band.mp (ha hy)).2.1) fun _ _ _ => (lamp_mem ..).1
  change 1 ≤ (L : ℝ) * b * average F N
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < N by positivity)
  rw [mul_assoc, average_mul, one_mul]
  exact le_trans (by exact_mod_cast hc : (N : ℝ) ≤ L * (b : ℝ) * A.card)
    (mul_le_mul_of_nonneg_left hm (by positivity))

theorem basin_pos (ht : Tendsto (average Settles) atTop (𝓝 p)) : 0 < p := by
  have hb : CollatzLocal.Passage.Bottom 1 := by
    refine ⟨by decide, by decide, ?_⟩
    intro i
    have h : collatzAccel 1 = 1 := by decide +kernel
    rw [Function.iterate_fixed h]
  have he : ∀ y, Odd y → Gate.Minimum 1 y → Settles y := by
    intro y hy hm
    obtain ⟨j, hj⟩ := hm.1
    obtain ⟨t, ht⟩ := exists_tmap_collatzAccel_iterate j hy
    exact ⟨clock y t, (ordinary y t).trans (ht.trans hj)⟩
  have hh := bottom_weight Gate.atom hb he ht
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)) (zero_lt_one.trans_le hh)

theorem basin_one (ht : Tendsto (average Settles) atTop (𝓝 1)) :
    ∀ x : ℕ, 0 < x → Settles x := by
  apply CollatzLocal.Passage.ordinary_reaches_of_accel
  intro x hx
  by_contra! hn
  obtain ⟨z, hz, hb⟩ := CollatzLocal.Passage.bottom_of_failure hx hn
  have he : ∀ y, Odd y → Gate.Minimum z y → ¬Settles y := by
    intro y hy hm hs
    obtain ⟨t, ht⟩ := first_hit hs
    have hh := (clocks hy.pos ht).2.1
    rw [oddPart_of_odd hy] at hh
    exact hz.not_ge ((hm.2 _).trans_eq hh)
  obtain ⟨q, hq⟩ := stable_density stable_settles.neg
  have eq := tendsto_nhds_unique ht (complement_limit hq)
  have h0 : q = 0 := by linarith
  have h1 := bottom_weight Gate.atom hb he hq
  rw [h0, mul_zero] at h1
  exact zero_lt_one.not_ge h1

end CollatzLocal.Pace
end
