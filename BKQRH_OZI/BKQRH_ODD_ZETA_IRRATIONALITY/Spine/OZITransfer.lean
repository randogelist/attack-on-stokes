import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZICore
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.MassGrowth

/-!
# Transfer of unweighted prime means

The real prime count dominates the mass already known to diverge.
An error tending to zero contributes an arbitrarily small tail and a
fixed finite initial sum divided by that prime count.
-/

noncomputable section
namespace BKQ
open Filter
open scoped BigOperators Topology

private theorem ozi_card_atTop :
    Tendsto (fun X => ((primeWindow 0 X).card : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 (pairMass_atTop 0 0) b] with X hX
  calc
    b ≤ pairMass 0 0 X := hX
    _ ≤ ∑ _p ∈ primeWindow 0 X, (1 : ℝ) := by
      unfold pairMass
      refine Finset.sum_le_sum fun p _ => ?_
      unfold primeWeight
      exact sub_le_self _ (by positivity)
    _ = ((primeWindow 0 X).card : ℝ) := by simp

private theorem ozi_card_pos :
    ∀ᶠ X in atTop, 0 < ((primeWindow 0 X).card : ℝ) :=
  ozi_card_atTop.eventually (eventually_gt_atTop 0)

theorem oziMean_one : Tendsto (oziMean (fun _ => 1)) atTop (𝓝 1) := by
  refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
  filter_upwards [ozi_card_pos] with X hX
  have hc : ((primeWindow 0 X).card : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold oziMean
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hc]

private theorem ozi_sum_bound (X N : ℕ) (d : ℕ → ℝ)
    (hd : ∀ p, 0 ≤ d p) {δ : ℝ} (hδ : 0 ≤ δ) (hN : ∀ p ≥ N, d p ≤ δ) :
    (∑ p ∈ primeWindow 0 X, d p) ≤
      (∑ p ∈ Finset.range N, d p) + δ * ((primeWindow 0 X).card : ℝ) := by
  let headCost (p : ℕ) : ℝ := if p < N then d p else 0
  have hhead : (∑ p ∈ primeWindow 0 X, headCost p) ≤ ∑ p ∈ Finset.range N, d p := by
    unfold headCost
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hd p)
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∑ p ∈ primeWindow 0 X, (headCost p + δ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : p < N
      · simp only [headCost, if_pos hp]
        exact le_add_of_nonneg_right hδ
      · simp only [headCost, if_neg hp, zero_add]
        exact hN p (le_of_not_gt hp)
    _ = (∑ p ∈ primeWindow 0 X, headCost p) + δ * ((primeWindow 0 X).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm δ]
    _ ≤ _ := add_le_add hhead le_rfl

theorem oziMean_perturb_bound (X N : ℕ) (f g : ℕ → ℂ)
    (hc : 0 < ((primeWindow 0 X).card : ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ p ≥ N, ‖f p - g p‖ ≤ δ) :
    ‖oziMean f X - oziMean g X‖ ≤
      (∑ p ∈ Finset.range N, ‖f p - g p‖) / ((primeWindow 0 X).card : ℝ) + δ := by
  unfold oziMean
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  exact (norm_sum_le _ _).trans
    (ozi_sum_bound X N (fun p => ‖f p - g p‖) (fun _ => norm_nonneg _) hδ hN)

theorem oziMean_sub_tendsto_zero {f g : ℕ → ℂ}
    (he : Tendsto (fun p => f p - g p) atTop (𝓝 0)) :
    Tendsto (fun X => oziMean f X - oziMean g X) atTop (𝓝 0) := by
  have hd : Tendsto (fun p => ‖f p - g p‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using he.norm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hδ))
  let C := ∑ p ∈ Finset.range N, ‖f p - g p‖
  have hC : Tendsto (fun X => C / ((primeWindow 0 X).card : ℝ)) atTop (𝓝 0) :=
    ozi_card_atTop.const_div_atTop C
  filter_upwards [hC.eventually (gt_mem_nhds hδ), ozi_card_pos] with X hX hc
  rw [dist_zero_right]
  refine lt_of_le_of_lt (oziMean_perturb_bound X N f g hc hδ.le
    (fun p hp => le_of_lt (hN p hp))) ?_
  change C / ((primeWindow 0 X).card : ℝ) + ε / 2 < ε
  have hlt : C / ((primeWindow 0 X).card : ℝ) < ε / 2 := hX
  linarith only [hlt]

theorem oziMean_perturb {f g : ℕ → ℂ}
    (he : Tendsto (fun p => f p - g p) atTop (𝓝 0)) {z : ℂ}
    (hg : Tendsto (oziMean g) atTop (𝓝 z)) : Tendsto (oziMean f) atTop (𝓝 z) := by
  simpa only [sub_add_cancel, zero_add] using (oziMean_sub_tendsto_zero he).add hg

end BKQ
end
