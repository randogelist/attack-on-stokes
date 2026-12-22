import AnnihilatorPNT.Spine.Staircase

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace AnnihilatorPNT

/-- A fixed finite prefix and a uniformly small tail bound the weighted error. -/
theorem stair_prefix_tail {w e : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (ht : ∀ n, N ≤ n → |e n| < δ)
    (x : ℝ) :
    |stair (fun n => w n * e n) x| ≤
      (∑ n ∈ Finset.Icc 2 N, |w n * e n|) + stair w x * δ := by
  let S := Finset.Icc 2 ⌊x⌋₊
  have hprefix : (∑ n ∈ S, if n ≤ N then |w n * e n| else 0) ≤
      ∑ n ∈ Finset.Icc 2 N, |w n * e n| := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro n hn
    obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, hle⟩
  have hterm (n : ℕ) :
      |w n * e n| ≤ (if n ≤ N then |w n * e n| else 0) + w n * δ := by
    by_cases hn : n ≤ N
    · rw [if_pos hn]
      exact le_add_of_nonneg_right (mul_nonneg (hw n) hδ)
    · rw [if_neg hn, zero_add, abs_mul, abs_of_nonneg (hw n)]
      exact mul_le_mul_of_nonneg_left (ht n (lt_of_not_ge hn).le).le (hw n)
  calc
    |stair (fun n => w n * e n) x| ≤ ∑ n ∈ S, |w n * e n| :=
      Finset.abs_sum_le_sum_abs (fun n => w n * e n) S
    _ ≤ ∑ n ∈ S, ((if n ≤ N then |w n * e n| else 0) + w n * δ) :=
      Finset.sum_le_sum (fun n _ => hterm n)
    _ ≤ (∑ n ∈ Finset.Icc 2 N, |w n * e n|) + stair w x * δ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add hprefix le_rfl

/-- A vanishing perturbation has zero normalized average under nonnegative
weights whose cumulative mass is asymptotic to the cutoff. -/
theorem transfer_small {w e : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hpnt : Tendsto (fun x : ℝ => stair w x / x) atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => stair (fun n => w n * e n) x / x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he (ε / 4) hδ)
  have ht (n : ℕ) (hn : N ≤ n) : |e n| < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero] using hN n hn
  let C := ∑ n ∈ Finset.Icc 2 N, |w n * e n|
  have hmass : ∀ᶠ x : ℝ in atTop, stair w x / x < 2 :=
    hpnt.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (C / (ε / 2)),
    hmass] with x hx hC hW
  have hprefix : C < x * (ε / 2) := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hC
  have htail := mul_lt_mul_of_pos_right ((div_lt_iff₀ hx).mp hW) hδ
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx, div_lt_iff₀ hx]
  refine lt_of_le_of_lt (stair_prefix_tail hw hδ.le ht x) ?_
  change C + stair w x * (ε / 4) < ε * x
  linarith only [hprefix, htail]

end AnnihilatorPNT

end
