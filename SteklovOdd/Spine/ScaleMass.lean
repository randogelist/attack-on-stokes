import Spine.ScaleFeature

/-! Identifying a finite feature trial with its odd cosine trace.
Evenness and half-turn symmetry give four copies of the positive half-arc. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem scaleFeature_eval_baseMode {N : ℕ} (c : EuclideanSpace ℝ (Fin N))
    {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) (s : ℝ) :
    inner ℝ c (scaleFeature N s) = trigEval (baseMode 1 a) s := by
  have h : trigEval (baseMode 1 a) s =
      ∑ i : Fin N, a i.val * Real.cos ((modeFreq 1 i.val : ℝ) * s) := by
    rw [eval_baseMode]
    exact (Finsupp.sum_of_support_subset a hs (fun j u => u * Real.cos ((modeFreq 1 j : ℝ) * s))
      (fun _ _ => zero_mul _)).trans
      (Finset.sum_range (n := N) (fun j => a j * Real.cos ((modeFreq 1 j : ℝ) * s)))
  rw [scaleFeature_eval, h]
  simp only [ha, modeFreq, Nat.mul_one]

private theorem baseMode_quarter_mass {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs t 2) (baseMode 1 a) =
      4 * (∫ s in (0 : ℝ)..(Real.pi * t / 2), (trigEval (baseMode 1 a) s) ^ 2) := by
  let f (s : ℝ) := (trigEval (baseMode 1 a) s) ^ 2
  have hc : Continuous f :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hp : Function.Periodic f Real.pi := by
    intro s
    have h := eval_baseMode_anti Nat.one_pos a s
    rw [Nat.mul_one, Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at h
    simp only [f, h, neg_sq]
  have he (s : ℝ) : f (-s) = f s := by
    simp only [f, eval_baseMode, mul_neg, Real.cos_neg]
  have hm : (∫ s in -(Real.pi * t / 2)..0, f s) = ∫ s in (0 : ℝ)..(Real.pi * t / 2), f s := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := Real.pi * t / 2)
    simp only [he, neg_zero] at h
    exact h.symm
  change (∫ s in symArcs t 2, f s) = 4 * (∫ s in (0 : ℝ)..(Real.pi * t / 2), f s)
  rw [two_arc_window_integral ht hc hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), hm]
  ring

theorem scaleFeature_mass {N : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (c : EuclideanSpace ℝ (Fin N)) {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (ha : ∀ i : Fin N, a i.val = c i * Real.sqrt (2 * scaleWeight N i.val)) :
    (∫ s in (0 : ℝ)..(Real.pi * t / 2), (inner ℝ c (scaleFeature N s)) ^ 2) / Real.pi =
      bdryL2 (symArcs t 2) (baseMode 1 a) / (4 * Real.pi) := by
  simp only [scaleFeature_eval_baseMode c hs ha, baseMode_quarter_mass ht]
  rw [div_eq_div_iff Real.pi_pos.ne' (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne']
  ring

end SteklovOdd
