import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
# Weighted exceedance sets

The Cauchy weight is integrable and strictly positive. Eventual pointwise
agreement outside a null set suffices for convergence of the weighted
integrals. Openness is only needed to recover emptiness from zero mass.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

private theorem lineContinuous : Continuous center := by
  unfold center
  fun_prop

theorem continuous_finitePrime (k : ℕ) : Continuous (finitePrime k) := by
  unfold finitePrime
  refine continuous_finsetSum _ ?_
  intro n _
  by_cases hn : n = 0
  · subst n
    simp only [primeTerm, LSeries.term_zero, zero_div]
    exact continuous_const
  · simp only [primeTerm, LSeries.term_of_ne_zero hn]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hp : Continuous (fun t => (n : ℂ) ^ center t) :=
      lineContinuous.const_cpow (Or.inl hn')
    apply Continuous.div_const
    exact continuous_const.div₀ hp (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))

theorem continuous_finitePole (k : ℕ) : Continuous (finitePole k) := by
  have hn (t : ℝ) : center t - 1 ≠ 0 := by
    intro ht
    have he := congrArg Complex.re ht
    norm_num [center] at he
  have hdiv (a : ℂ) (j : ℕ) : Continuous (fun t => a / (center t - 1) ^ j) := by
    have hd : Continuous (fun t => (center t - 1) ^ j) := by
      unfold center
      fun_prop
    exact continuous_const.div₀ hd (fun t => pow_ne_zero _ (hn t))
  let u := (Real.log ((10 : ℝ)^(k+1)) : ℂ)
  have he : Continuous (fun t => Complex.exp ((1 - center t) * u)) := by
    unfold center
    fun_prop
  have hs : Continuous (fun t => ∑ j ∈ Finset.range (k+1),
      u^j / (j.factorial : ℂ) / (center t - 1)^(k+1-j)) := by
    refine continuous_finsetSum _ ?_
    intro j _
    exact hdiv (u^j / (j.factorial : ℂ)) (k+1-j)
  exact (hdiv 1 (k+1)).sub (he.mul hs)

theorem measurableSet_exceed (k : ℕ) : MeasurableSet (exceed k) := by
  have hc : Continuous (discrepancy k) :=
    (continuous_finitePrime k).sub (continuous_finitePole k)
  have h0 : Continuous (fun _ : ℝ => (2/3 : ℝ)^(k+1)) := continuous_const
  exact (isOpen_lt h0 hc.norm).measurableSet

theorem cauchyWeight_pos (t : ℝ) : 0 < weight t := by
  unfold weight
  positivity

theorem cauchyWeight_integrable : Integrable weight volume := by
  have hd : Continuous (fun t : ℝ => Real.pi * (4 + t ^ 2)) := by fun_prop
  have hw : Continuous weight := by
    unfold weight
    exact continuous_const.div₀ hd (fun t => by positivity)
  refine integrable_inv_one_add_sq.mono' hw.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (cauchyWeight_pos t).le, weight, ← one_div (1 + t ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    2 * (1 + t ^ 2) ≤ 2 * (4 + t ^ 2) := by linarith
    _ ≤ Real.pi * (4 + t ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) (by positivity)

/-- No uniform separation of the exceptional heights is required. -/
theorem mass_limit {E : ℕ → Set ℝ} {S : Set ℝ}
    (hE : ∀ r, MeasurableSet (E r)) (_hS : IsOpen S)
    (h : ∀ᵐ t : ℝ ∂volume, ∀ᶠ r : ℕ in atTop, t ∈ E r ↔ t ∈ S) :
    Tendsto (fun r => mass (E r)) atTop (𝓝 (mass S)) := by
  unfold mass
  refine tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun r => (E r).indicator weight) (f := S.indicator weight) weight
    (fun r => (cauchyWeight_integrable.indicator (hE r)).aestronglyMeasurable)
    cauchyWeight_integrable ?_ ?_
  · intro r
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ E r
    · simp only [Set.indicator_of_mem ht, Real.norm_of_nonneg (cauchyWeight_pos t).le, le_refl]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact (cauchyWeight_pos t).le
  · filter_upwards [h] with t ht
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [ht] with r hr
    by_cases hs : t ∈ S
    · rw [Set.indicator_of_mem (hr.mpr hs), Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem (mt hr.mp hs), Set.indicator_of_notMem hs]

/-- Every nonempty open set contains positive weighted mass. -/
theorem mass_zero_iff {S : Set ℝ} (hS : IsOpen S) : mass S = 0 ↔ S = ∅ := by
  constructor
  · intro hz
    by_contra hn
    have hnonneg : 0 ≤ S.indicator weight := by
      intro t
      change 0 ≤ S.indicator weight t
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht]
        exact (cauchyWeight_pos t).le
      · simp only [Set.indicator_of_notMem ht, le_refl]
    have hsub : S ⊆ Function.support (S.indicator weight) := by
      intro t ht
      change S.indicator weight t ≠ 0
      rw [Set.indicator_of_mem ht]
      exact (cauchyWeight_pos t).ne'
    have hp : 0 < mass S := by
      apply (integral_pos_iff_support_of_nonneg hnonneg
        (cauchyWeight_integrable.indicator hS.measurableSet)).mpr
      exact lt_of_lt_of_le (hS.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hn))
        (measure_mono hsub)
    exact hp.ne' hz
  · rintro rfl
    simp [mass]

end AHVR.PrimeReconstruction.GPExceedance
