import FRONTIER_PRIME.AxisUnit.Defs

/-!
# Uniformly summable profiles on the unit interval

Each moment changes by at most the uniform error. Applying this bound
to the finite partial sums works for an arbitrary index type.
-/

namespace FrontierPrime.AU
open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

private theorem profile_moment_integrable (k : ℕ) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ => t ^ (2 * k) * F t) volume 0 1 := by
  have hw : Continuous (fun t : ℝ => t ^ (2 * k)) := continuous_pow _
  exact (hw.continuousOn.mul hc).intervalIntegrable_of_Icc zero_le_one

private theorem moment_error (k : ℕ) {F G : ℝ → ℝ} {δ : ℝ}
    (hf : ContinuousOn F (Set.Icc 0 1)) (hg : ContinuousOn G (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (F t) (G t) < δ) :
    dist (moment k G) (moment k F) ≤ δ := by
  have hu : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖t ^ (2 * k) * F t - t ^ (2 * k) * G t‖ ≤ δ := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hw : ‖t ^ (2 * k)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht'.1 _)]
      exact pow_le_one₀ ht'.1 ht'.2
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
    simpa only [dist_eq_norm] using (h t ht').le
  unfold moment
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub
    (profile_moment_integrable k hf) (profile_moment_integrable k hg)]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => t ^ (2 * k) * F t - t ^ (2 * k) * G t) hu

private theorem moment_hasSum {ι : Type} (P : ι → ℝ → ℝ) {F : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (P i) (Set.Icc 0 1))
    (hf : ContinuousOn F (Set.Icc 0 1))
    (hu : HasSumUniformlyOn P F (Set.Icc 0 1)) (k : ℕ) :
    HasSum (fun i => moment k (P i)) (moment k F) := by
  change Tendsto (fun u : Finset ι => ∑ i ∈ u, moment k (P i)) atTop (𝓝 (moment k F))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu.tendstoUniformlyOn
    (ε / 2) (half_pos hε)] with u h
  have hcu : ContinuousOn (fun t => ∑ i ∈ u, P i t) (Set.Icc 0 1) :=
    continuousOn_finsetSum u fun i _ => hc i
  have he : moment k (fun t => ∑ i ∈ u, P i t) = ∑ i ∈ u, moment k (P i) := by
    unfold moment
    simp only [Finset.mul_sum]
    exact intervalIntegral.integral_finsetSum (s := u)
      (f := fun i t => t ^ (2 * k) * P i t) (fun i _ => profile_moment_integrable k (hc i))
  change dist (∑ i ∈ u, moment k (P i)) (moment k F) < ε
  rw [← he]
  exact lt_of_le_of_lt (moment_error k hf hcu h) (half_lt_self hε)

theorem profile_sum {ι : Type} (P : ι → ℝ → ℝ) {B : ι → ℝ} (hb : Summable B)
    (hc : ∀ i, ContinuousOn (P i) (Set.Icc 0 1))
    (h : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, |P i t| ≤ B i) :
    ContinuousOn (fun t => ∑' i, P i t) (Set.Icc 0 1) ∧
      (∀ k, HasSum (fun i => scale k * moment k (P i))
        (scale k * moment k (fun t => ∑' i, P i t))) ∧
      (∀ v, 2 ≤ v → HasSum (fun i => readout v (P i))
        (readout v (fun t => ∑' i, P i t))) := by
  have hn : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ‖P i t‖ ≤ B i := by
    simpa only [Real.norm_eq_abs] using h
  have hu : HasSumUniformlyOn P (fun t => ∑' i, P i t) (Set.Icc 0 1) :=
    HasSumUniformlyOn.of_norm_le_summable hb hn
  have hf := continuousOn_tsum hc hb hn
  refine ⟨hf, fun k => (moment_hasSum P hc hf hu k).mul_left (scale k), ?_⟩
  intro v hv
  have height (x : ℝ) (hx : 1 ≤ x) :
      HasSum (fun i => atHeight (P i) x) (atHeight (fun t => ∑' i, P i t) x) := by
    have hi : x⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr (zero_le_one.trans hx), inv_le_one_of_one_le₀ hx⟩
    exact (hu.hasSum hi).mul_left (x ^ 4)
  have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  exact ((height ((v : ℝ) + 1) (by linarith)).sub (height (v : ℝ) (by linarith))).sub
    ((height 2 (by norm_num)).sub (height 1 le_rfl))

end FrontierPrime.AU
