import Spine.BandApprox

/-! Relative truncation error for the odd cosine profile. Retaining a
fraction of the low modes in the residual makes the error proportional
to the gap between the finite profile and the full-circle value. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem relative_low_cost {d w : ℝ} (hd : 0 < d) (hc : 0 < 1 - d)
    (hw : 1 ≤ w) (a : ℝ) :
    w * ((1 - d) * a) ^ 2 / (1 - d) + (a - (1 - d) * a) ^ 2 / d ≤ w * a ^ 2 := by
  have hl : w * ((1 - d) * a) ^ 2 / (1 - d) = w * (1 - d) * a ^ 2 :=
    (div_eq_iff hc.ne').mpr (by ring)
  have hr : (a - (1 - d) * a) ^ 2 / d = d * a ^ 2 :=
    (div_eq_iff hd.ne').mpr (by ring)
  rw [hl, hr]
  linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hd.le (sq_nonneg a))]

private theorem relative_band_cost {N : ℕ} {d : ℝ} (hd : 0 < d) (hc : 0 < 1 - d)
    (hf : 1 / d = 2 * (N : ℝ) + 1) (a : ℕ →₀ ℝ) :
    let h := (1 - d) • lowBand N a
    dirichletEnergy (baseMode 1 h) / (1 - d) +
      (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 (a - h)) x) ^ 2) / d ≤
      dirichletEnergy (baseMode 1 a) := by
  intro h
  let s := a.support ∪ (h.support ∪ (a - h).support)
  have ha : a.support ⊆ s := Finset.subset_union_left
  have hh : h.support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have hg : (a - h).support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have e₁ : (∑ i ∈ h.support, (modeFreq 1 i : ℝ) * (h i) ^ 2) =
      ∑ i ∈ s, (modeFreq 1 i : ℝ) * (h i) ^ 2 :=
    Finsupp.sum_of_support_subset h hh (fun i b => (modeFreq 1 i : ℝ) * b ^ 2) (by simp)
  have e₂ : (∑ i ∈ (a - h).support, ((a - h) i) ^ 2) =
      ∑ i ∈ s, ((a - h) i) ^ 2 :=
    Finsupp.sum_of_support_subset _ hg (fun _ b => b ^ 2) (by simp)
  have e₃ : (∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2) =
      ∑ i ∈ s, (modeFreq 1 i : ℝ) * (a i) ^ 2 :=
    Finsupp.sum_of_support_subset a ha (fun i b => (modeFreq 1 i : ℝ) * b ^ 2) (by simp)
  rw [energy_baseMode_formula Nat.one_pos, energy_baseMode_formula Nat.one_pos,
    full_baseMode_mass, e₁, e₂, e₃, mul_div_assoc, mul_div_assoc, ← mul_add,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le
  intro i _
  simp only [Finsupp.sub_apply, h, Finsupp.smul_apply, smul_eq_mul, lowBand, Finsupp.filter_apply]
  by_cases hi : i < N
  · rw [if_pos hi]
    exact relative_low_cost hd hc (Nat.one_le_cast.mpr (le_modeFreq 1 i)) (a i)
  have hn : 2 * N + 1 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have hw : 2 * (N : ℝ) + 1 ≤ modeFreq 1 i := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le.mpr hn : ((2 * N + 1 : ℕ) : ℝ) ≤ modeFreq 1 i)
  rw [if_neg hi, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_add,
    show (a i) ^ 2 / d = (1 / d) * (a i) ^ 2 by ring, hf]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

theorem oddCosRecip_relative_band {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip t ≤ bandProfile N t + (1 - bandProfile N t) / (2 * (N : ℝ) + 1) := by
  let d := 1 / (2 * (N : ℝ) + 1)
  have hm : 1 < 2 * (N : ℝ) + 1 := by
    linarith only [(Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hp := zero_lt_one.trans hm
  have hd : 0 < d := one_div_pos.mpr hp
  have hc : 0 < 1 - d :=
    sub_pos.mpr ((div_lt_iff₀ hp).mpr (by rw [one_mul]; exact hm))
  have hf : 1 / d = 2 * (N : ℝ) + 1 := by simp only [d, one_div, inv_inv]
  have hL := mul_pos (bandProfile_pos hN ht) hc
  have hΓ : symArcs t 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [show bandProfile N t + (1 - bandProfile N t) / (2 * (N : ℝ) + 1) =
      bandProfile N t * (1 - d) + d by unfold d; ring]
  apply oddCosRecip_le_of_mass ht (add_pos hL hd)
  intro a
  let h := (1 - d) • lowBand N a
  have hs : h.support ⊆ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra hn
    apply Finsupp.mem_support_iff.mp hi
    simp only [h, Finsupp.smul_apply, smul_eq_mul, lowBand, Finsupp.filter_apply,
      if_neg hn, mul_zero]
  have hu : bdryL2 (symArcs t 2) (baseMode 1 h) ≤
      bandProfile N t * (1 - d) * (dirichletEnergy (baseMode 1 h) / (1 - d)) := by
    rw [mul_assoc, mul_div_cancel₀ _ hc.ne']
    exact mass_le_bandProfile hs t
  let g := a - h
  let T := ∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 g) x) ^ 2
  have hv : bdryL2 (symArcs t 2) (baseMode 1 g) ≤ d * (T / d) := by
    rw [mul_div_cancel₀ _ hd.ne']
    let f (x : ℝ) := (trigEval (baseMode 1 g) x) ^ 2
    have hc' : Continuous f := (analyticOnNhd_trigEval _).continuous.pow 2
    have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
      hc'.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    unfold T
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  have he (x : ℝ) : trigEval (baseMode 1 a) x =
      trigEval (baseMode 1 h) x + trigEval (baseMode 1 g) x := by
    let f (i : ℕ) (b : ℝ) := b * Real.cos ((modeFreq 1 i : ℝ) * x)
    have ha (u v : ℕ →₀ ℝ) : (u + v).sum f = u.sum f + v.sum f :=
      Finsupp.sum_add_index' (h := f) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    simp only [eval_baseMode]
    change a.sum f = h.sum f + (a - h).sum f
    rw [← ha, add_comm, sub_add_cancel]
  exact (band_mass_le_cost hΓ he hL hd hu hv).trans
    (mul_le_mul_of_nonneg_left (relative_band_cost hd hc hf a) (add_pos hL hd).le)

end SteklovOdd
