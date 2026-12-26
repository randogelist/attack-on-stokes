import Spine.SunTraceSelect
import Spine.SunThreshold

/-! Every density is dominated in variance by an indicator. Hence
indicator maximizers obey the exact quantile rule, including ties. -/

namespace SteklovOdd

open Set Filter MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f ρ : ℝ → ℝ} {m : ℝ} {E : Set ℝ}

noncomputable def sunInd (E : Set ℝ) : ℝ → ℝ := E.indicator (fun _ => 1)

theorem sunInd_mul (E : Set ℝ) (g : ℝ → ℝ) (x : ℝ) :
    sunInd E x * g x = E.indicator g x := by
  by_cases hx : x ∈ E <;> simp [sunInd, hx]

omit [IsFiniteMeasure μ] in
theorem sunInd_moment (hE : MeasurableSet E) (g : ℝ → ℝ) :
    (∫ x, sunInd E x * g x ∂μ) = ∫ x in E, g x ∂μ := by
  simp only [sunInd_mul E g, integral_indicator hE]

theorem sunInd_density (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hE : MeasurableSet E) (hm : μ.real E = m) : SunDensity μ m f (sunInd E) := by
  refine ⟨Eventually.of_forall (fun x => ?_), (integrable_const _).indicator hE, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ E <;> simp [sunInd, hx]
  · rw [sunInd, integral_indicator hE, setIntegral_one_eq_measureReal, hm]
  · simp only [sunInd_mul E f]
    exact hi.indicator hE
  · simp only [sunInd_mul E (fun x => f x ^ 2)]
    exact hj.indicator hE

omit [IsFiniteMeasure μ] in
private theorem sun_wgate {g h : ℝ → ℝ} (hρ : SunDensity μ m f ρ)
    (hg : Integrable (fun x => ρ x * g x) μ)
    (hg' : Integrable (fun x => sunInd E x * g x) μ)
    (hz : ∀ x, g x = 0 → h x = 0)
    (hp : ∀ x ∈ E, 0 ≤ g x) (hn : ∀ x ∉ E, g x ≤ 0) :
    (∫ x, ρ x * g x ∂μ) ≤ (∫ x, sunInd E x * g x ∂μ) ∧
    ((∫ x, ρ x * g x ∂μ) = (∫ x, sunInd E x * g x ∂μ) →
      (∫ x, ρ x * h x ∂μ) = (∫ x, sunInd E x * h x ∂μ)) := by
  let D (x : ℝ) := sunInd E x * g x - ρ x * g x
  have hd : 0 ≤ᵐ[μ] D := by
    filter_upwards [hρ.bounds] with x hx
    change 0 ≤ sunInd E x * g x - ρ x * g x
    rw [← sub_mul]
    by_cases he : x ∈ E
    · rw [sunInd, indicator_of_mem he]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (hp x he)
    · rw [sunInd, indicator_of_notMem he]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) (hn x he)
  have he : (∫ x, D x ∂μ) = (∫ x, sunInd E x * g x ∂μ) - ∫ x, ρ x * g x ∂μ :=
    integral_sub hg' hg
  refine ⟨sub_nonneg.mp ((integral_nonneg_of_ae hd).trans_eq he), ?_⟩
  intro heq
  have hi : Integrable D μ := hg'.sub hg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hd hi).mp
    (he.trans (sub_eq_zero.mpr heq.symm))
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  change sunInd E x * g x - ρ x * g x = 0 at hx
  by_cases h₁ : g x = 0
  · simp [hz x h₁]
  · rw [mul_right_cancel₀ h₁ (sub_eq_zero.mp hx)]

omit [IsFiniteMeasure μ] in
private theorem sun_wscore (hρ : SunDensity μ m f ρ) (c k : ℝ) :
    Integrable (fun x => ρ x * (k * (f x - c))) μ ∧
    (∫ x, ρ x * (k * (f x - c)) ∂μ) = k * ((∫ x, ρ x * f x ∂μ) - m * c) := by
  have he (x : ℝ) : ρ x * (k * (f x - c)) = k * (ρ x * f x - ρ x * c) := by ring
  have hi := hρ.integrable.mul_const c
  simp only [he]
  refine ⟨(hρ.first.sub hi).const_mul k, ?_⟩
  rw [integral_const_mul, integral_sub hρ.first hi, integral_mul_const, hρ.mass]

private theorem sun_linear_wgate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hρ : SunDensity μ m f ρ) (he : μ.real E = m)
    (c k : ℝ) (hk : k ≠ 0)
    (hp : ∀ x ∈ E, 0 ≤ k * (f x - c)) (hn : ∀ x ∉ E, k * (f x - c) ≤ 0) :
    k * (∫ x, ρ x * f x ∂μ) ≤ k * (∫ x in E, f x ∂μ) ∧
    ((∫ x, ρ x * f x ∂μ) = (∫ x in E, f x ∂μ) →
      (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ)) := by
  have hiE := sunInd_density hi hj hE he
  have h := sun_wgate (g := fun x => k * (f x - c)) (h := fun x => f x ^ 2 - c ^ 2)
    hρ (sun_wscore hρ c k).1 (sun_wscore hiE c k).1 (fun x hx => by
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk), sub_self]) hp hn
  rw [(sun_wscore hρ c k).2, (sun_wscore hiE c k).2, sunInd_moment hE f] at h
  constructor
  · linarith only [h.1]
  · intro hq
    have hh := h.2 (by rw [hq])
    have hsub {η : ℝ → ℝ} (hη : SunDensity μ m f η) :
        (∫ x, η x * (f x ^ 2 - c ^ 2) ∂μ) = (∫ x, η x * f x ^ 2 ∂μ) - m * c ^ 2 := by
      simp only [mul_sub]
      rw [integral_sub hη.second (hη.integrable.mul_const (c^2)), integral_mul_const, hη.mass]
    rw [hsub hρ, hsub hiE, sunInd_moment hE (fun x => f x ^ 2)] at hh
    linarith only [hh]

private theorem sun_quad_wgate (hi : Integrable f μ)
    (hj : Integrable (fun x => f x ^ 2) μ) (hE : MeasurableSet E)
    (hρ : SunDensity μ m f ρ) (he : μ.real E = m)
    (heq : (∫ x, ρ x * f x ∂μ) = (∫ x in E, f x ∂μ)) (a b : ℝ)
    (hp : ∀ x ∈ E, 0 ≤ (f x - a) * (f x - b))
    (hn : ∀ x ∉ E, (f x - a) * (f x - b) ≤ 0) :
    (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in E, f x ^ 2 ∂μ) := by
  let c := (a+b)/2
  let q := ((a-b)/2)^2
  let g (x : ℝ) := (f x - c)^2 - q
  have hg (x : ℝ) : g x = (f x - a)*(f x - b) := by unfold g c q; ring
  have hiE := sunInd_density hi hj hE he
  have h := (sun_wgate (g := g) (h := g) hρ (hρ.score c q).1 (hiE.score c q).1
    (fun _ h => h) (fun x hx => (hp x hx).trans_eq (hg x).symm)
      (fun x hx => (hg x).le.trans (hn x hx))).1
  unfold g at h
  rw [(hρ.score c q).2, (hiE.score c q).2, sunInd_moment hE f,
    sunInd_moment hE (fun x => f x ^ 2), heq] at h
  linarith only [h]

variable {Q : ℝ → Set ℝ}

private theorem sun_weighted_domination
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    (hm : 0 < m) (hT : m < μ.real univ)
    (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hρ : SunDensity μ m f ρ) :
    ∃ t ∈ Icc 0 m, (∫ x, ρ x * f x ∂μ) = (∫ x in sunTailPair μ m Q t, f x ∂μ) ∧
      (∫ x, ρ x * f x ^ 2 ∂μ) ≤ (∫ x in sunTailPair μ m Q t, f x ^ 2 ∂μ) := by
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
  have htop := sun_linear_wgate hi hj h₀.1 hρ h₀.2.1 b 1 one_ne_zero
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
  have hbot := sun_linear_wgate hi hj h₁.1 hρ h₁.2.1 a (-1) (by simp)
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
    (show (∫ x, ρ x * f x ∂μ) ∈ Icc (∫ x in P m, f x ∂μ) (∫ x in P 0, f x ∂μ) from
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
  apply sun_quad_wgate hi hj hP.1 hρ hP.2.1 heq.symm c d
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

theorem sun_density_dominated [NullSingletonClass μ] (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hρ : SunDensity μ m f ρ) :
    ∃ Γ, MeasurableSet Γ ∧ μ.real Γ = m ∧ sunWeightedVariance μ m f ρ ≤
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m := by
  classical
  have hall (t : ℝ) : ∃ E, t ∈ Icc 0 (μ.real univ) → SunLowerCut μ f t E := by
    by_cases h : t ∈ Icc 0 (μ.real univ)
    · obtain ⟨E, hE⟩ := sun_lower_cut hf (hm.trans hT) h
      exact ⟨E, fun _ => hE⟩
    · exact ⟨∅, fun ht => (h ht).elim⟩
  choose Q hQ using hall
  obtain ⟨t, ht, h₁, h₂⟩ := sun_weighted_domination hQ hm hT hi hj hρ
  have hp := sun_pair_properties hQ hm hT ht
  refine ⟨_, hp.1, hp.2.1, ?_⟩
  unfold sunWeightedVariance
  rw [h₁]
  exact sub_le_sub h₂ le_rfl

theorem sun_trace_threshold_measure [NullSingletonClass μ] (hm : 0 < m) (hT : m < μ.real univ)
    (hf : Measurable f) (hi : Integrable f μ) (hj : Integrable (fun x => f x ^ 2) μ)
    (hE : MeasurableSet E) (hEm : μ.real E = m)
    (hmax : ∀ Γ, MeasurableSet Γ → μ.real Γ = m →
      (∫ x in Γ, f x ^ 2 ∂μ) - (∫ x in Γ, f x ∂μ)^2/m ≤
      (∫ x in E, f x ^ 2 ∂μ) - (∫ x in E, f x ∂μ)^2/m) :
    ∃ q : ℝ, ∀ᵐ x ∂μ, (q < (f x - (∫ y in E, f y ∂μ)/m)^2 → x ∈ E) ∧
        ((f x - (∫ y in E, f y ∂μ)/m)^2 < q → x ∉ E) := by
  let d := (∫ y in E, f y ∂μ) / m
  have hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f (sunInd E) := by
    intro σ hσ
    obtain ⟨Γ, hΓ, hΓm, hv⟩ := sun_density_dominated hm hT hf hi hj hσ
    unfold sunWeightedVariance
    rw [sunInd_moment hE f, sunInd_moment hE (fun x => f x ^ 2)]
    exact hv.trans (hmax Γ hΓ hΓm)
  have he := sunInd_density hi hj hE hEm
  have hd : (∫ x, sunInd E x * f x ∂μ) = m*d := by
    unfold d
    rw [sunInd_moment hE f, mul_div_cancel₀ _ hm.ne']
  have hg : Measurable (fun x => -((f x - d)^2)) := ((hf.sub measurable_const).pow_const 2).neg
  obtain ⟨G, hG⟩ := sun_lower_cut hg (hm.trans hT) ⟨hm.le, hT.le⟩
  obtain ⟨c, hc, hc'⟩ := hG.level hm hT
  have hη := sunInd_density hi hj hG.meas hG.mass
  have hq : ∀ᵐ x ∂μ, (-c < (f x - d)^2 → sunInd G x = 1) ∧
      ((f x - d)^2 < -c → sunInd G x = 0) := by
    refine Eventually.of_forall (fun x => ?_)
    constructor
    · intro h
      have hx : x ∈ G := by
        by_contra hn
        have hle : c ≤ -((f x - d)^2) := hc' x hn
        linarith
      exact indicator_of_mem hx _
    · intro h
      have hx : x ∉ G := by
        intro hn
        have hle : -((f x - d)^2) ≤ c := hc x hn
        linarith
      exact indicator_of_notMem hx _
  refine ⟨-c, ?_⟩
  filter_upwards [sun_threshold_of_variance_max hm he hopt hd hη hq] with x hx
  constructor
  · intro h
    by_contra hn
    have hh := hx.1 h
    simp [sunInd, hn] at hh
  · intro h hn
    have hh := hx.2 h
    simp [sunInd, hn] at hh

theorem sun_trace_threshold {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ico (0:ℝ) (2*Real.pi)))
    (hj : IntegrableOn (fun x => f x ^ 2) (Ico (0:ℝ) (2*Real.pi)))
    {E : Set ℝ} (he : E ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2*Real.pi*α))
    (hmax : ∀ Γ, (Γ ⊆ Ico (0:ℝ) (2*Real.pi) ∧ MeasurableSet Γ ∧
      volume Γ = ENNReal.ofReal (2*Real.pi*α)) →
      sunTraceVariance (2*Real.pi*α) Γ f ≤ sunTraceVariance (2*Real.pi*α) E f) :
    ∃ q : ℝ, ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
      ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E) := by
  let S := Ico (0:ℝ) (2*Real.pi)
  let ν := (volume : Measure ℝ).restrict S
  have hvol : ν univ = ENNReal.ofReal (2*Real.pi) := by
    simp only [ν, S, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ico, sub_zero]
  have : IsFiniteMeasure ν := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hm := mul_pos Real.two_pi_pos ha.1
  have hT : 2*Real.pi*α < ν.real univ := by
    have hh := mul_lt_mul_of_pos_left ha.2 Real.two_pi_pos
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simpa only [mul_one] using hh
  have hint : E ∩ S = E := inter_eq_left.mpr he.1
  have he' : ν.real E = 2*Real.pi*α := by
    rw [measureReal_def, show ν E = volume E from by
      simp only [ν, Measure.restrict_apply he.2.1, hint],
      he.2.2, ENNReal.toReal_ofReal hm.le]
  have hopt : ∀ Γ, MeasurableSet Γ → ν.real Γ = 2*Real.pi*α →
      (∫ x in Γ, f x ^ 2 ∂ν) - (∫ x in Γ, f x ∂ν)^2/(2*Real.pi*α) ≤
      (∫ x in E, f x ^ 2 ∂ν) - (∫ x in E, f x ∂ν)^2/(2*Real.pi*α) := by
    intro Γ hΓ hΓm
    have hmass : volume (Γ ∩ S) = ENNReal.ofReal (2*Real.pi*α) := by
      rw [← hΓm, ofReal_measureReal]
      exact (Measure.restrict_apply hΓ).symm
    simp only [ν, Measure.restrict_restrict hΓ, Measure.restrict_restrict he.2.1, hint]
    exact hmax (Γ ∩ S) ⟨inter_subset_right, hΓ.inter measurableSet_Ico, hmass⟩
  have h := sun_trace_threshold_measure hm hT hf hi hj he.2.1 he' hopt
  simp only [ν, Measure.restrict_restrict he.2.1, hint] at h
  exact h

#print axioms sun_density_dominated
#print axioms sun_trace_threshold

end SteklovOdd
