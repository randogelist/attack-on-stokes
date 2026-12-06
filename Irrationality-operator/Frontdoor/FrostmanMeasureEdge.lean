import Frontdoor.FrostmanScaleEdge

/-!
# FRONTDOOR: a conditional native lower Hausdorff measure theorem

The interval-grid hypothesis forces all singletons to have zero mass.
Consequently the adjacent-scale interval estimate extends to every set
of sufficiently small diameter, including sets of diameter zero. A
rescaling of the measure then fits mathlib's Hausdorff comparison theorem.

The coding measure and its grid estimate remain explicit inputs here.
There are no project research axiom calls in this module.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NumberTheory.Frontdoor

/-- Exponential prefix growth makes the grid estimate nonatomic. -/
theorem singleton_mass_zero_of_intervalGridBound
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (ν : Measure ℝ) (hgrid : IntervalGridBound b s ν) (x : ℝ) :
    ν {x} = 0 := by
  have hbound : ∀ n : ℕ,
      ν {x} ≤ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hgridn : ν {x} ≤ ENNReal.ofReal (2 / (prefixCount b s n : ℝ)) := by
      simpa only [sub_self, zero_mul, zero_add, Set.Icc_self] using
        hgrid n x x le_rfl
    have hcount : (2 : ℝ) ^ n ≤ (prefixCount b s n : ℝ) := by
      exact_mod_cast two_pow_le_prefixCount b hb s n
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv : 2 / (prefixCount b s n : ℝ) ≤ 2 / (2 : ℝ) ^ n := by
      apply (div_le_div_iff₀ (prefixCount_cast_positive b hb s n) hpow).2
      exact mul_le_mul_of_nonneg_left hcount (by norm_num)
    have hmajor : 2 / (prefixCount b s n : ℝ) ≤
        (2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      simpa only [div_eq_mul_inv, inv_pow, one_mul] using hdiv
    exact hgridn.trans (ENNReal.ofReal_le_ofReal hmajor)
  have hlimR : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n)
      atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using
      summable_geometric_two.tendsto_atTop_zero.const_mul (2 : ℝ)
  have hlim : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) * (1 / 2 : ℝ) ^ n))
      atTop (nhds (0 : ENNReal)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlimR
  have hzero : ν {x} ≤ (0 : ENNReal) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall hbound)
  exact le_antisymm hzero zero_le

/-- The interval estimate controls every small set, including diameter-zero sets. -/
theorem set_mass_le_of_scale_balance
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (ν : Measure ℝ) (hgrid : IntervalGridBound b s ν)
    (c : ℝ) (hc : 0 < c) (N : ℕ)
    (hbalance : ∀ n : ℕ, N ≤ n →
      c ≤ (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
    (A : Set ℝ)
    (hA : Metric.ediam A ≤ ENNReal.ofReal (coverWidth b s N / 4)) :
    ν A ≤ ENNReal.ofReal (24 / c) * Metric.ediam A ^ s := by
  have hD : 0 < coverWidth b s N := coverWidth_positive b hb s N
  have hfinite : Metric.ediam A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  let δ : ℝ := Metric.diam A
  have hδnonneg : 0 ≤ δ := Metric.diam_nonneg
  have hδsmall : δ ≤ coverWidth b s N / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA
  have hδreal : ENNReal.ofReal δ = Metric.ediam A :=
    ENNReal.ofReal_toReal hfinite
  by_cases hempty : A = ∅
  · subst A
    simp
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  by_cases hδzero : δ = 0
  · have hsub : A ⊆ {x} := by
      intro y hy
      have hdist : dist y x ≤ δ := Metric.dist_le_diam_of_mem' hfinite hy hx
      have hdistZero : dist y x = 0 :=
        le_antisymm (by simpa only [hδzero] using hdist) dist_nonneg
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hdistZero)
    calc
      ν A ≤ ν {x} := measure_mono hsub
      _ = 0 := singleton_mass_zero_of_intervalGridBound b hb s ν hgrid x
      _ ≤ ENNReal.ofReal (24 / c) * Metric.ediam A ^ s := zero_le
  have hδpos : 0 < δ := lt_of_le_of_ne hδnonneg (Ne.symm hδzero)
  have hsub : A ⊆ Set.Icc (x - δ) (x + δ) := by
    intro y hy
    have hdist : dist y x ≤ δ := Metric.dist_le_diam_of_mem' hfinite hy hx
    have habs : |y - x| ≤ δ := by simpa only [Real.dist_eq] using hdist
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hinterval := interval_mass_le_of_scale_balance
    b hb s hs ht ν hgrid c hc N hbalance (x - δ) (x + δ)
    (by linarith) (by linarith)
  have hlength : (x + δ) - (x - δ) = 2 * δ := by ring
  rw [hlength] at hinterval
  have htwo : (2 : ℝ) ^ s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht.le
  have hδpow : 0 ≤ δ ^ s := (Real.rpow_pos_of_pos hδpos s).le
  have hscale : (12 / c) * (2 * δ) ^ s ≤ (24 / c) * δ ^ s := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδnonneg]
    calc
      (12 / c) * ((2 : ℝ) ^ s * δ ^ s) ≤ (12 / c) * (2 * δ ^ s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htwo hδpow) (by positivity)
      _ = (24 / c) * δ ^ s := by ring
  calc
    ν A ≤ ν (Set.Icc (x - δ) (x + δ)) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((12 / c) * (2 * δ) ^ s) := hinterval
    _ ≤ ENNReal.ofReal ((24 / c) * δ ^ s) := ENNReal.ofReal_le_ofReal hscale
    _ = ENNReal.ofReal (24 / c) * Metric.ediam A ^ s := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 24 / c),
        ← ENNReal.ofReal_rpow_of_nonneg hδnonneg hs.le, hδreal]

/-- The concrete scale limit supplies finite positive Frostman constants. -/
theorem frostman_bound_of_intervalGridBound
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (ν : Measure ℝ) (hgrid : IntervalGridBound b s ν) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧
      ∀ A : Set ℝ, Metric.ediam A ≤ ENNReal.ofReal ε →
        ν A ≤ ENNReal.ofReal K * Metric.ediam A ^ s := by
  obtain ⟨c, hc, N, hbalance⟩ := exists_eventual_scale_lower b hb s hs ht
  have hD : 0 < coverWidth b s N := coverWidth_positive b hb s N
  refine ⟨24 / c, coverWidth b s N / 4, by positivity, by positivity, ?_⟩
  intro A hA
  exact set_mass_le_of_scale_balance b hb s hs ht ν hgrid c hc N hbalance A hA

/-- Normalize a finite Frostman constant before invoking Hausdorff comparison. -/
theorem hausdorffMeasure_pos_of_frostman_bound
    (s K ε : ℝ) (ν : Measure ℝ) (S : Set ℝ)
    (hK : 0 < K) (hε : 0 < ε) (hmass : ν S = 1)
    (hbound : ∀ A : Set ℝ, Metric.ediam A ≤ ENNReal.ofReal ε →
      ν A ≤ ENNReal.ofReal K * Metric.ediam A ^ s) :
    0 < Measure.hausdorffMeasure s S := by
  let μ : Measure ℝ := ENNReal.ofReal (K⁻¹) • ν
  have hscale : ENNReal.ofReal (K⁻¹) * ENNReal.ofReal K = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
    have heq : K⁻¹ * K = 1 := by field_simp [hK.ne']
    rw [heq, ENNReal.ofReal_one]
  have hcmp : μ ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s μ (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.mpr hε)
    intro A hA
    calc
      μ A = ENNReal.ofReal (K⁻¹) * ν A := by
        simp only [μ, Measure.smul_apply, smul_eq_mul]
      _ ≤ ENNReal.ofReal (K⁻¹) * (ENNReal.ofReal K * Metric.ediam A ^ s) :=
        mul_le_mul_of_nonneg_left (hbound A hA) zero_le
      _ = Metric.ediam A ^ s := by rw [← mul_assoc, hscale, one_mul]
  have hμS : μ S = ENNReal.ofReal (K⁻¹) := by
    simp only [μ, Measure.smul_apply, smul_eq_mul, hmass, mul_one]
  have hpos : 0 < μ S := by
    rw [hμS]
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hK)
  exact hpos.trans_le (Measure.le_iff'.1 hcmp S)

/-- The only remaining inputs are full mass on the family and the interval grid bound. -/
theorem hausdorffMeasure_pos_of_intervalGridBound
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (ν : Measure ℝ) (hmass : ν (H b s) = 1)
    (hgrid : IntervalGridBound b s ν) :
    0 < Measure.hausdorffMeasure s (H b s) := by
  obtain ⟨K, ε, hK, hε, hbound⟩ :=
    frostman_bound_of_intervalGridBound b hb s hs ht ν hgrid
  exact hausdorffMeasure_pos_of_frostman_bound
    s K ε ν (H b s) hK hε hmass hbound

end NumberTheory.Frontdoor
