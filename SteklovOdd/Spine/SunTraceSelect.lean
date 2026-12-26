import Spine.SunTraceCut
import Spine.SunTraceValue
import Mathlib.Topology.Order.IntermediateValue

/-! Selection by opposite tails. Match the first moment by sliding the
two cuts together. A quadratic vanishing on the two levels then compares
the second moments. This avoids a weak compactness argument for densities. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {m : ℝ} {E Γ : Set ℝ}

private theorem sun_gate {g h : ℝ → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hz : ∀ x, g x = 0 → h x = 0) (hE : MeasurableSet E) (hΓ : MeasurableSet Γ)
    (hp : ∀ x ∈ E, 0 ≤ g x) (hn : ∀ x ∉ E, g x ≤ 0) :
    (∫ x in Γ, g x ∂μ) ≤ (∫ x in E, g x ∂μ) ∧
    ((∫ x in Γ, g x ∂μ) = (∫ x in E, g x ∂μ) →
      (∫ x in Γ, h x ∂μ) = (∫ x in E, h x ∂μ)) := by
  let D (x : ℝ) := E.indicator g x - Γ.indicator g x
  have hd : 0 ≤ᵐ[μ] D := by
    refine Eventually.of_forall (fun x => ?_)
    change 0 ≤ E.indicator g x - Γ.indicator g x
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ Γ <;>
      simp [hx, hy, hp, hn] <;> first | exact hp _ hx | exact hn _ hx
  have hi : Integrable D μ := (hg.indicator hE).sub (hg.indicator hΓ)
  have he : (∫ x, D x ∂μ) = (∫ x in E, g x ∂μ) - ∫ x in Γ, g x ∂μ := by
    unfold D
    rw [integral_sub (hg.indicator hE) (hg.indicator hΓ), integral_indicator hE, integral_indicator hΓ]
  refine ⟨sub_nonneg.mp (he ▸ integral_nonneg_of_ae hd : 0 ≤
    (∫ x in E, g x ∂μ) - ∫ x in Γ, g x ∂μ), ?_⟩
  intro heq
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hd hi).mp
    (he.trans (sub_eq_zero.mpr heq.symm))
  rw [← integral_indicator hΓ, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  change E.indicator g x - Γ.indicator g x = 0 at hx
  by_cases he' : x ∈ E <;> by_cases hg' : x ∈ Γ <;>
    simp [he', hg'] at hx ⊢ <;> simp [hz x hx]

private theorem sun_linear_gate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hΓ : MeasurableSet Γ) (he : μ.real E = μ.real Γ)
    (c k : ℝ) (hk : k ≠ 0)
    (hp : ∀ x ∈ E, 0 ≤ k * (f x - c)) (hn : ∀ x ∉ E, k * (f x - c) ≤ 0) :
    k * (∫ x in Γ, f x ∂μ) ≤ k * (∫ x in E, f x ∂μ) ∧
    ((∫ x in Γ, f x ∂μ) = (∫ x in E, f x ∂μ) →
      (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ)) := by
  have hc : Integrable (fun _ : ℝ => c) μ := integrable_const _
  have hs : Integrable (fun _ : ℝ => c^2) μ := integrable_const _
  have h := sun_gate (g := fun x => k * (f x - c)) (h := fun x => f x ^ 2 - c ^ 2)
    ((hi.sub hc).const_mul k) (hj.sub hs) (fun x hx => by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk), sub_self]) hE hΓ hp hn
  simp only [integral_const_mul, integral_sub hi.integrableOn hc.integrableOn,
    integral_sub hj.integrableOn hs.integrableOn, setIntegral_const, smul_eq_mul, he] at h
  constructor
  · linarith only [h.1]
  · intro hq
    have hh := h.2 (by rw [hq])
    linarith only [hh]

private theorem sun_quad_gate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hΓ : MeasurableSet Γ) (he : μ.real E = μ.real Γ)
    (heq : (∫ x in Γ, f x ∂μ) = (∫ x in E, f x ∂μ)) (a b : ℝ)
    (hp : ∀ x ∈ E, 0 ≤ (f x - a) * (f x - b))
    (hn : ∀ x ∉ E, (f x - a) * (f x - b) ≤ 0) :
    (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ) := by
  let g (x : ℝ) := f x ^ 2 - (a+b)*f x + a*b
  have hg (x : ℝ) : g x = (f x - a)*(f x - b) := by unfold g; ring
  have hc : Integrable (fun _ : ℝ => a*b) μ := integrable_const _
  have hk : Integrable (fun x => (a+b)*f x) μ := hi.const_mul _
  have hd : Integrable (fun x => f x ^ 2 - (a+b)*f x) μ := hj.sub hk
  have h := (sun_gate (g := g) (h := g) (hd.add hc) (hd.add hc) (fun _ h => h)
    hE hΓ (fun x hx => (hp x hx).trans_eq (hg x).symm)
      (fun x hx => (hg x).le.trans (hn x hx))).1
  simp only [g, integral_add hd.integrableOn hc.integrableOn,
      integral_sub hj.integrableOn hk.integrableOn, integral_const_mul,
      setIntegral_const, smul_eq_mul, he, heq] at h
  linarith only [h]

noncomputable def sunTailPair (μ : Measure ℝ) (m : ℝ) (Q : ℝ → Set ℝ) (t : ℝ) :=
  Q t ∪ (Q (μ.real univ - m + t))ᶜ

variable {Q : ℝ → Set ℝ}

private theorem sun_pair_properties
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (_hm : 0 < m) (hT : m < μ.real univ) {t : ℝ} (ht : t ∈ Icc 0 m) :
    MeasurableSet (sunTailPair μ m Q t) ∧ μ.real (sunTailPair μ m Q t) = m ∧
    ∀ g : ℝ → ℝ, Integrable g μ →
    (∫ x in sunTailPair μ m Q t, g x ∂μ) =
      (∫ x in Q t, g x ∂μ) + ((∫ x, g x ∂μ) - ∫ x in Q (μ.real univ - m + t), g x ∂μ) := by
  have hp : t ∈ Icc 0 (μ.real univ) := ⟨ht.1, ht.2.trans hT.le⟩
  have hr : μ.real univ - m + t ∈ Icc 0 (μ.real univ) :=
    ⟨add_nonneg (sub_nonneg.mpr hT.le) ht.1, by linarith [ht.2]⟩
  have hn := sun_lower_nested hQ hp hr (by linarith only [hT])
  have hd : Disjoint (Q t) (Q (μ.real univ - m + t))ᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (hn hx)
  have hl := hQ t hp
  have hu := hQ _ hr
  unfold sunTailPair
  refine ⟨hl.meas.union hu.meas.compl, ?_, ?_⟩
  · rw [measureReal_union hd hu.meas.compl, measureReal_compl hu.meas, hu.mass, hl.mass]
    ring
  · intro g hi
    rw [setIntegral_union hd hu.meas.compl hi.integrableOn hi.integrableOn,
      setIntegral_compl hu.meas hi]

private theorem sun_pair_continuous
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ) {g : ℝ → ℝ} (hi : Integrable g μ) :
    ContinuousOn (fun t => ∫ x in sunTailPair μ m Q t, g x ∂μ) (Icc 0 m) := by
  have hc := sun_lower_continuous hQ hi
  have hm' : MapsTo (fun t => μ.real univ - m + t) (Icc 0 m) (Icc 0 (μ.real univ)) :=
    fun t ht => ⟨add_nonneg (sub_nonneg.mpr hT.le) ht.1, by dsimp; linarith [ht.2]⟩
  have h₁ := hc.mono (Icc_subset_Icc le_rfl hT.le)
  have h₂ := hc.comp ((continuous_const : Continuous (fun _ : ℝ => μ.real univ - m)).add continuous_id).continuousOn hm'
  have h₃ : ContinuousOn (fun _ : ℝ => ∫ x, g x ∂μ) (Icc 0 m) := continuousOn_const
  exact (h₁.add (h₃.sub h₂)).congr (fun _ ht => (sun_pair_properties hQ hm hT ht).2.2 g hi)

private theorem sun_pair_domination
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ)
    (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hΓ : MeasurableSet Γ) (hΓm : μ.real Γ = m) :
    ∃ t ∈ Icc 0 m, (∫ x in Γ, f x ∂μ) = (∫ x in sunTailPair μ m Q t, f x ∂μ) ∧
      (∫ x in Γ, f x ^ 2 ∂μ) ≤ (∫ x in sunTailPair μ m Q t, f x ^ 2 ∂μ) := by
  let T := μ.real univ
  let P := sunTailPair μ m Q
  have he : P 0 = (Q (T-m))ᶜ := by
    have hz := (hQ 0 ⟨le_rfl, (hm.trans hT).le⟩).empty rfl
    simp [P, sunTailPair, T, hz]
  have hu : P m = Q m := by
    have h := (hQ _ ⟨(hm.trans hT).le, le_rfl⟩).full rfl
    simp [P, sunTailPair, h]
  have hz : T-m ∈ Icc (0:ℝ) T :=
    ⟨sub_nonneg.mpr hT.le, sub_le_self _ hm.le⟩
  obtain ⟨b, hb, hb'⟩ := (hQ _ hz).level (sub_pos.mpr hT) (sub_lt_self _ hm)
  obtain ⟨a, ha, ha'⟩ := (hQ m ⟨hm.le, hT.le⟩).level hm hT
  have h₀ := sun_pair_properties hQ hm hT (left_mem_Icc.mpr hm.le)
  have h₁ := sun_pair_properties hQ hm hT (right_mem_Icc.mpr hm.le)
  have htop := sun_linear_gate hi hj h₀.1 hΓ (h₀.2.1.trans hΓm.symm) b 1 one_ne_zero
    (fun x hx => by
      change x ∈ P 0 at hx
      rw [he] at hx
      rw [one_mul]
      exact sub_nonneg.mpr (hb' x hx))
    (fun x hx => by
      change x ∉ P 0 at hx
      rw [he, mem_compl_iff, not_not] at hx
      rw [one_mul]
      exact sub_nonpos.mpr (hb x hx))
  have hbot := sun_linear_gate hi hj h₁.1 hΓ (h₁.2.1.trans hΓm.symm) a (-1) (by simp)
    (fun x hx => by
      change x ∈ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonneg, sub_nonpos] using ha x hx)
    (fun x hx => by
      change x ∉ P m at hx
      rw [hu] at hx
      simpa only [neg_one_mul, neg_nonpos, sub_nonneg] using ha' x hx)
  have hc := sun_pair_continuous hQ hm hT hi
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hm.le hc
    (show (∫ x in Γ, f x ∂μ) ∈ Icc (∫ x in P m, f x ∂μ) (∫ x in P 0, f x ∂μ) from
      ⟨by simpa only [neg_one_mul, neg_le_neg_iff] using hbot.1,
        by simpa only [one_mul] using htop.1⟩)
  refine ⟨t, ht, heq.symm, ?_⟩
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    exact htop.2 heq.symm
  rcases ht.2.eq_or_lt with h | hq
  · subst t
    exact hbot.2 heq.symm
  have hL := hQ t ⟨hp.le, hq.le.trans hT.le⟩
  have hu' : T-m+t ∈ Icc (0:ℝ) T := ⟨add_nonneg hz.1 hp.le, by linarith⟩
  have hR := hQ _ hu'
  obtain ⟨c, hc, hc'⟩ := hL.level hp (hq.trans hT)
  obtain ⟨d, hd, hd'⟩ := hR.level (add_pos_of_nonneg_of_pos hz.1 hp) (by dsimp [T]; linarith)
  have hcd : c ≤ d := by
    by_contra! h
    have hsub : Q (T-m+t) ⊆ Q t := by
      intro x hx
      by_contra hnx
      exact h.not_ge ((hc' x hnx).trans (hd x hx))
    have hle := measureReal_mono (μ := μ) hsub
    rw [hR.mass, hL.mass] at hle
    linarith only [hle, show m < T from hT]
  have hP := sun_pair_properties hQ hm hT ht
  apply sun_quad_gate hi hj hP.1 hΓ (hP.2.1.trans hΓm.symm) heq.symm c d
  · rintro x (hx | hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc x hx))
        (sub_nonpos.mpr ((hc x hx).trans hcd))
    · exact mul_nonneg (sub_nonneg.mpr (hcd.trans (hd' x hx))) (sub_nonneg.mpr (hd' x hx))
  · intro x hx
    have h₁ : x ∉ Q t := fun h => hx (Or.inl h)
    have h₂ : x ∈ Q (T-m+t) := by
      by_contra h
      exact hx (Or.inr h)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc' x h₁)) (sub_nonpos.mpr (hd x h₂))

theorem sun_trace_select_measure [NullSingletonClass μ]
    (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ) :
    ∃ E, MeasurableSet E ∧ μ.real E = m ∧ ∀ Γ, MeasurableSet Γ → μ.real Γ = m →
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m ≤
      (∫ x in E, f x ^ 2 ∂μ) - (∫ x in E, f x ∂μ)^2/m := by
  classical
  have hall (t : ℝ) : ∃ E, t ∈ Icc 0 (μ.real univ) → SunLowerCut μ f t E := by
    by_cases h : t ∈ Icc 0 (μ.real univ)
    · obtain ⟨E, hE⟩ := sun_lower_cut hf (hm.trans hT) h
      exact ⟨E, fun _ => hE⟩
    · exact ⟨∅, fun ht => (h ht).elim⟩
  choose Q hQ using hall
  have hc := (sun_pair_continuous hQ hm hT hj).sub
    (((sun_pair_continuous hQ hm hT hi).pow 2).div_const m)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hm.le) hc
  have he := sun_pair_properties hQ hm hT ht
  refine ⟨_, he.1, he.2.1, ?_⟩
  intro Γ hΓ hΓm
  obtain ⟨s, hs, hfirst, hsecond⟩ := sun_pair_domination hQ hm hT hi hj hΓ hΓm
  rw [hfirst]
  exact (sub_le_sub hsecond (le_refl _)).trans (hmax hs)

theorem sun_trace_select {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) (hf : Measurable f)
    (hi : IntegrableOn f (Ico (0:ℝ) (2*Real.pi)))
    (hj : IntegrableOn (fun x => f x ^ 2) (Ico (0:ℝ) (2*Real.pi))) :
    ∃ E, (E ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2*Real.pi*α)) ∧ ∀ Γ, (Γ ⊆ Ico (0:ℝ) (2*Real.pi) ∧
        MeasurableSet Γ ∧ volume Γ = ENNReal.ofReal (2*Real.pi*α)) →
      sunTraceVariance (2*Real.pi*α) Γ f ≤ sunTraceVariance (2*Real.pi*α) E f := by
  let S := Ico (0:ℝ) (2*Real.pi)
  let ν := (volume : Measure ℝ).restrict S
  have hvol : ν univ = ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, S, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ico, sub_zero]
  letI : IsFiniteMeasure ν := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hm := mul_pos Real.two_pi_pos ha.1
  have hT : 2*Real.pi*α < ν.real univ := by
    have hh := mul_lt_mul_of_pos_left ha.2 Real.two_pi_pos
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simpa only [mul_one] using hh
  obtain ⟨E, he, he', hmax⟩ := sun_trace_select_measure (μ := ν) hm hT hf hi hj
  have hmass : volume (E ∩ S) = ENNReal.ofReal (2*Real.pi*α) := by
    rw [← he', ofReal_measureReal]
    exact (Measure.restrict_apply he).symm
  refine ⟨E ∩ S, ⟨inter_subset_right, he.inter measurableSet_Ico, hmass⟩, ?_⟩
  rintro Γ ⟨hΓ, hme, hv⟩
  have hint : Γ ∩ S = Γ := inter_eq_left.mpr hΓ
  have hΓm : ν.real Γ = 2*Real.pi*α := by
    rw [measureReal_def, show ν Γ = volume Γ from by
      simp only [ν, Measure.restrict_apply hme, hint],
      hv, ENNReal.toReal_ofReal hm.le]
  have h := hmax Γ hme hΓm
  simp only [ν, Measure.restrict_restrict hme, Measure.restrict_restrict he,
    hint] at h
  exact h

#print axioms sun_trace_select_measure
#print axioms sun_trace_select

end SteklovOdd
