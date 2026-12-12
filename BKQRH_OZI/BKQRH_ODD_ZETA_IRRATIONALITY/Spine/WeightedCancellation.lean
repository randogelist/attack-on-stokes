import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePerturbation
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.LevelCount

/-! Move the fixed-progression cancellation estimate through the actual BKQR weights. -/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

private def truncatedWeight (k H p : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p

private def partialMoment (k j H : ℕ) (f : ℕ → ℂ) (X : ℕ) : ℂ :=
  (∑ p ∈ primeWindow j X, (truncatedWeight k H p : ℂ) * f p) / (pairMass k j X : ℂ)

private theorem partial_expand (k j H : ℕ) (f : ℕ → ℂ) (X : ℕ) :
    partialMoment k j H f X =
      ∑ h ∈ Finset.range H, (levelCoeff k h : ℂ) *
        ((∑ p ∈ primeWindow j X, (levelTest k h p : ℂ) * f p) / (pairMass k j X : ℂ)) := by
  unfold partialMoment truncatedWeight
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc]

def LevelCancellation (k j : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ h : ℕ, Tendsto (fun X => (∑ p ∈ levelPrimes k j h X, f p) /
    ((levelPrimes k j h X).card : ℂ)) atTop (𝓝 0)

private theorem partial_limit (k j H : ℕ) (f : ℕ → ℂ) (hf : LevelCancellation k j f) :
    Tendsto (partialMoment k j H f) atTop (𝓝 0) := by
  have ht (h : ℕ) := (level_tendsto k j h f (hf h)).const_mul (levelCoeff k h : ℂ)
  have hsum := tendsto_finsetSum (Finset.range H) (fun h _ => ht h)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  exact hsum.congr' (Eventually.of_forall fun X => (partial_expand k j H f X).symm)

private theorem partial_error (k j H X : ℕ) (l : ℤ) (f : ℕ → ℝ)
    (hm : 0 < pairMass k j X) :
    ‖normalizedMoment k j X l f - partialMoment k j H (fun p => phaseChar l (f p)) X‖ ≤
      (1 / (oddOrder k : ℝ)^5)^H := by
  unfold normalizedMoment partialMoment
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_of_nonneg hm.le]
  apply (div_le_iff₀ hm).mpr
  rw [pairMass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hprime := (Finset.mem_filter.mp hp).2.1
  have hc : ‖phaseChar l (f p)‖ = 1 := by
    unfold phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [← sub_mul, norm_mul, hc, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact level_error_sharp k p H hprime.one_lt

/-- Each layer of the weight selects one fixed progression. No estimate uniform
in the level is used. Truncation error is bounded before passage to a limit. -/
theorem weighted_cancel (k j : ℕ) (l : ℤ) (f : ℕ → ℝ)
    (hf : LevelCancellation k j (fun p => phaseChar l (f p))) :
    Tendsto (fun X => normalizedMoment k j X l f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨H, hH⟩ := ((level_decay k).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hpow : (1 / (oddOrder k : ℝ)^5)^H < ε / 2 := hH
  have ht := partial_limit k j H _ hf
  filter_upwards [pairMass_eventually_pos k j,
    Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with X hm hx
  have he := partial_error k j H X l f hm
  rw [← dist_eq_norm] at he
  refine (dist_triangle _ (partialMoment k j H (fun p => phaseChar l (f p)) X) _).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add he hx.le) (by linarith)

end BKQ
end
