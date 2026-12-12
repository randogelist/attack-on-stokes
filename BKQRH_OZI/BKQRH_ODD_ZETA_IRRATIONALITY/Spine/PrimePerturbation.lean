import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.MassGrowth

/-!
# Stability of prime moments under a vanishing phase error

The cutoff, order, progression and frequency are fixed in the finite
estimate. For the limit only the cutoff varies. The initial segment has
fixed total cost and the remaining segment contributes at most δ after
normalization.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace BKQ

def normalizedMoment (k j X : ℕ) (l : ℤ) (f : ℕ → ℝ) : ℂ :=
  (∑ p ∈ primeWindow j X, (primeWeight k p : ℂ) * phaseChar l (f p)) /
    (pairMass k j X : ℂ)

theorem normalizedMoment_primePhase (k j X : ℕ) (l : ℤ) :
    normalizedMoment k j X l (primePhase k) = primeMoment k j X l := rfl

private theorem char_add (l : ℤ) (x y : ℝ) :
    phaseChar l (x + y) = phaseChar l x * phaseChar l y := by
  unfold phaseChar
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem char_difference (l : ℤ) (x y : ℝ) :
    ‖phaseChar l x - phaseChar l y‖ = ‖phaseChar l (x - y) - 1‖ := by
  have hnorm : ‖phaseChar l y‖ = 1 := by
    unfold phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have heq : phaseChar l x - phaseChar l y =
      (phaseChar l (x - y) - 1) * phaseChar l y := by
    rw [sub_mul, one_mul, ← char_add, sub_add_cancel]
  rw [heq, norm_mul, hnorm, mul_one]

theorem char_difference_vanishes (l : ℤ) {f g : ℕ → ℝ}
    (he : Tendsto (fun p => f p - g p) atTop (𝓝 0)) :
    Tendsto (fun p => ‖phaseChar l (f p) - phaseChar l (g p)‖) atTop (𝓝 0) := by
  have hc : Continuous (phaseChar l) := by
    unfold phaseChar
    fun_prop
  have hzero : phaseChar l 0 = 1 := by simp [phaseChar]
  have ht : Tendsto (fun p => phaseChar l (f p - g p)) atTop (𝓝 1) := by
    rw [← hzero]
    exact (hc.tendsto 0).comp he
  simp_rw [char_difference]
  simpa only [sub_self, norm_zero] using
    (ht.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm

private theorem initial_and_tail (k j X N : ℕ) (d : ℕ → ℝ)
    (hd : ∀ p, 0 ≤ d p) {δ : ℝ} (hδ : 0 ≤ δ) (hN : ∀ p ≥ N, d p ≤ δ) :
    (∑ p ∈ primeWindow j X, primeWeight k p * d p) ≤
      (∑ p ∈ Finset.range N, primeWeight k p * d p) + δ * pairMass k j X := by
  let initial (p : ℕ) : ℝ := if p < N then primeWeight k p * d p else 0
  have hsmall : (∑ p ∈ primeWindow j X, initial p) ≤
      ∑ p ∈ Finset.range N, primeWeight k p * d p := by
    unfold initial
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ => mul_nonneg (primeWeight_nonneg k p) (hd p))
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∑ p ∈ primeWindow j X, (initial p + δ * primeWeight k p) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : p < N
      · simp only [initial, if_pos hp]
        exact le_add_of_nonneg_right (mul_nonneg hδ (primeWeight_nonneg k p))
      · simp only [initial, if_neg hp, zero_add]
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hN p (le_of_not_gt hp)) (primeWeight_nonneg k p)
    _ = (∑ p ∈ primeWindow j X, initial p) + δ * pairMass k j X := by
      rw [Finset.sum_add_distrib, pairMass, Finset.mul_sum]
    _ ≤ _ := add_le_add hsmall le_rfl

/-- The finite head of the phase difference is divided by the full mass. -/
theorem perturb_moment_bound (k j X N : ℕ) (l : ℤ) (f g : ℕ → ℝ)
    (hm : 0 < pairMass k j X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ p ≥ N, ‖phaseChar l (f p) - phaseChar l (g p)‖ ≤ δ) :
    ‖normalizedMoment k j X l f - normalizedMoment k j X l g‖ ≤
      (∑ p ∈ Finset.range N, primeWeight k p * ‖phaseChar l (f p) - phaseChar l (g p)‖) /
        pairMass k j X + δ := by
  unfold normalizedMoment
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_of_nonneg hm.le]
  apply (div_le_iff₀ hm).mpr
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  refine (norm_sum_le _ _).trans (le_trans ?_ (initial_and_tail k j X N
    (fun p => ‖phaseChar l (f p) - phaseChar l (g p)‖) (fun _ => norm_nonneg _) hδ hN))
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (primeWeight_nonneg k p)]

theorem normalizedMoment_sub_tendsto_zero (k j : ℕ) (l : ℤ) {f g : ℕ → ℝ}
    (he : Tendsto (fun p => f p - g p) atTop (𝓝 0)) :
    Tendsto (fun X => normalizedMoment k j X l f - normalizedMoment k j X l g)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((char_difference_vanishes l he).eventually (gt_mem_nhds hδ))
  let C := ∑ p ∈ Finset.range N, primeWeight k p * ‖phaseChar l (f p) - phaseChar l (g p)‖
  have hC : Tendsto (fun X => C / pairMass k j X) atTop (𝓝 0) :=
    (pairMass_atTop k j).const_div_atTop C
  filter_upwards [hC.eventually (gt_mem_nhds hδ), pairMass_eventually_pos k j] with X hc hm
  rw [dist_zero_right]
  refine lt_of_le_of_lt (perturb_moment_bound k j X N l f g hm hδ.le
    (fun p hp => le_of_lt (hN p hp))) ?_
  change C / pairMass k j X + ε / 2 < ε
  have hlt : C / pairMass k j X < ε / 2 := hc
  linarith only [hlt]

/-- Replacing a phase by an asymptotically equal one preserves its limit. -/
theorem perturb_moment (k j : ℕ) (l : ℤ) {f g : ℕ → ℝ}
    (he : Tendsto (fun p => f p - g p) atTop (𝓝 0)) {z : ℂ}
    (hg : Tendsto (fun X => normalizedMoment k j X l g) atTop (𝓝 z)) :
    Tendsto (fun X => normalizedMoment k j X l f) atTop (𝓝 z) := by
  simpa only [sub_add_cancel, zero_add] using
    (normalizedMoment_sub_tendsto_zero k j l he).add hg

end BKQ

end
