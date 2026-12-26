import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial segments for the order given by a trace with ties broken by position.
Every mass is attained and the integrals along these segments are continuous. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {t : ℝ}

theorem sun_quantile (hf : Measurable f) (ht : 0 < t) (hT : t < μ.real univ) :
    ∃ c : ℝ, μ.real {x | f x < c} ≤ t ∧ t ≤ μ.real {x | f x ≤ c} := by
  let F (c : ℝ) := {x | f x ≤ c}
  have hm : Monotone F := fun _ _ h _ hx => le_trans hx h
  have hme (c : ℝ) : MeasurableSet (F c) := measurableSet_le hf measurable_const
  let A := {c : ℝ | ENNReal.ofReal t ≤ μ (F c)}
  have hpos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have ht' : ENNReal.ofReal t < μ univ := by
    rw [← ofReal_measureReal (μ := μ) (s := univ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hT)).mpr hT
  have hne : A.Nonempty := by
    by_contra h
    have hu : (⋃ c, F c) = univ :=
      eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨f x, show f x ≤ f x from le_rfl⟩)
    apply ht'.not_ge
    rw [← hu, hm.measure_iUnion]
    exact iSup_le fun c => le_of_not_ge (fun hc => h ⟨c, hc⟩)
  have hlo : BddBelow A := by
    have hl : ∃ c, μ (F c) < ENNReal.ofReal t := by
      by_contra! h
      have hi : (⋂ c, F c) = ∅ := by
        ext x
        simp only [mem_iInter, F, mem_ofPred_eq, notMem_empty, iff_false]
        exact fun hx => (lt_irrefl (f x)) ((hx (f x - 1)).trans_lt (sub_lt_self _ one_pos))
      have hh := tendsto_measure_iInter_atBot (μ := μ)
        (fun i => (hme i).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
      rw [hi, measure_empty] at hh
      exact hpos.not_ge (ge_of_tendsto hh (Eventually.of_forall h))
    obtain ⟨c, hc⟩ := hl
    exact ⟨c, fun b hb => le_of_not_gt (fun h => hc.not_ge (le_trans hb (measure_mono (hm h.le))))⟩
  let c := sInf A
  refine ⟨c, ?_, ?_⟩
  · have hh : μ {x | f x < c} ≤ ENNReal.ofReal t := by
      let S (i : ℕ) := F (c - 1 / ((i : ℝ)+1))
      have hmon : Monotone S := by
        intro i j hij
        apply hm
        exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
          (by linarith only [show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij])) _
      have eq : {x | f x < c} = ⋃ i, S i := by
        ext x
        rw [mem_iUnion]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr (show f x < c from hx))
          exact ⟨i, by change f x ≤ c - 1 / ((i : ℝ)+1); linarith⟩
        · rintro ⟨i, hi⟩
          exact lt_of_le_of_lt (show f x ≤ c - 1 / ((i : ℝ)+1) from hi)
            (sub_lt_self _ (by positivity))
      rw [eq, hmon.measure_iUnion]
      refine iSup_le (fun i => le_of_not_ge ?_)
      intro h
      have hc : c ≤ c - 1 / ((i : ℝ)+1) := csInf_le hlo h
      exact (sub_lt_self _ (show (0:ℝ) < 1 / ((i : ℝ)+1) by positivity)).not_ge hc
    simpa only [measureReal_def, ENNReal.toReal_ofReal ht.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)
  · have hh := tendsto_measure_biInter_gt (μ := μ) (s := F) (a := c)
      (fun r _ => (hme r).nullMeasurableSet) (fun _ _ _ hij => hm hij)
      ⟨c+1, lt_add_one _, measure_ne_top _ _⟩
    have eq : (⋂ r > c, F r) = F c := by
      ext x
      simp only [F, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h => le_of_not_gt (fun h' => by
        obtain ⟨r, hr, hr'⟩ := exists_between h'
        exact hr'.not_ge (h r hr)), fun hx _ h => hx.trans h.le⟩
    rw [eq] at hh
    have hub : ENNReal.ofReal t ≤ μ (F c) := by
      refine ge_of_tendsto hh ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne (show sInf A < r from hr)
      exact le_trans hs (measure_mono (hm hsr.le))
    simpa only [measureReal_def, ENNReal.toReal_ofReal ht.le, F] using
      (ENNReal.toReal_mono (measure_ne_top μ _) hub)

structure SunLowerCut (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) (E : Set ℝ) : Prop where
  meas : MeasurableSet E
  mass : μ.real E = t
  lower : ∀ x ∈ E, ∀ y, f y < f x ∨ (f y = f x ∧ y ≤ x) → y ∈ E
  level : 0 < t → t < μ.real univ →
    ∃ c : ℝ, (∀ x ∈ E, f x ≤ c) ∧ (∀ x ∉ E, c ≤ f x)
  empty : t = 0 → E = ∅
  full : t = μ.real univ → E = univ

theorem sun_lower_cut [NullSingletonClass μ] (hf : Measurable f) (hμ : 0 < μ.real univ)
    (ht : t ∈ Icc 0 (μ.real univ)) : ∃ E, SunLowerCut μ f t E := by
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    refine ⟨∅, MeasurableSet.empty, by simp, by simp, ?_, fun _ => rfl, ?_⟩
    · exact fun h => (lt_irrefl _ h).elim
    · exact fun h => (hμ.ne h).elim
  rcases ht.2.eq_or_lt with h | hT
  · subst t
    exact ⟨univ, MeasurableSet.univ, rfl, by simp,
      fun _ h => (lt_irrefl _ h).elim, fun h => (hμ.ne' h).elim, fun _ => rfl⟩
  obtain ⟨c, hl, hh⟩ := sun_quantile hf hp hT
  let L := {x | f x < c}
  let U := {x | f x = c}
  have hL : MeasurableSet L := measurableSet_lt hf measurable_const
  have hU : MeasurableSet U := hf (measurableSet_singleton c)
  have hd : Disjoint L U := disjoint_left.mpr fun x hl hu => (show f x < c from hl).ne hu
  have hu : t - μ.real L ≤ μ.real U := by
    have he : {x | f x ≤ c} = L ∪ U := by
      ext x
      change f x ≤ c ↔ f x < c ∨ f x = c
      exact le_iff_lt_or_eq
    rw [he, measureReal_union hd hU] at hh
    linarith
  have hex : ∃ V : Set ℝ, MeasurableSet V ∧ (∀ x ∈ V, ∀ y ≤ x, y ∈ V) ∧
      μ.real (U ∩ V) = t - μ.real L := by
    rcases (sub_nonneg.mpr hl).eq_or_lt with he | hpos
    · exact ⟨∅, MeasurableSet.empty, by simp, by simpa [L] using he⟩
    rcases hu.eq_or_lt with he | hlt
    · exact ⟨univ, MeasurableSet.univ, by simp, by simpa using he.symm⟩
    have he : (μ.restrict U).real univ = μ.real U := by simp [measureReal_def]
    obtain ⟨b, hb, hb'⟩ := sun_quantile (μ := μ.restrict U) (f := id) measurable_id hpos
      (by rw [he]; exact hlt)
    change (μ.restrict U).real (Iio b) ≤ _ at hb
    change _ ≤ (μ.restrict U).real (Iic b) at hb'
    rw [measureReal_def, measure_congr (Iio_ae_eq_Iic (μ := μ.restrict U) (a := b))] at hb
    have heq : (μ.restrict U).real (Iic b) = t - μ.real L := le_antisymm hb hb'
    refine ⟨Iic b, measurableSet_Iic, fun x hx _ hy => hy.trans (show x ≤ b from hx), ?_⟩
    rwa [measureReal_restrict_apply measurableSet_Iic, inter_comm] at heq
  obtain ⟨V, hV, hinit, hm⟩ := hex
  refine ⟨L ∪ (U ∩ V), hL.union (hU.inter hV), ?_, ?_, ?_,
    fun h => (hp.ne' h).elim, fun h => (hT.ne h).elim⟩
  · rw [measureReal_union (hd.mono_right inter_subset_left) (hU.inter hV), hm]
    ring
  · intro x hx y hy
    rcases hx with hx | ⟨hx,hv⟩
    · exact Or.inl (lt_of_le_of_lt (hy.elim le_of_lt (fun h => h.1.le)) hx)
    · rcases hy with hy | ⟨he,hy⟩
      · exact Or.inl (hy.trans_eq hx)
      · exact Or.inr ⟨he.trans hx, hinit x hv y hy⟩
  · refine fun _ _ => ⟨c, ?_, ?_⟩
    · rintro x (hx | ⟨hx,_⟩)
      · exact le_of_lt hx
      · exact le_of_eq hx
    · exact fun _ hx => le_of_not_gt (fun h => hx (Or.inl h))

theorem sun_lower_nested {Q : ℝ → Set ℝ}
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t)) :
    MonotoneOn Q (Icc 0 (μ.real univ)) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | h
  · exact Subset.rfl
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn
  have hh : Q t ⊆ Q s := by
    intro y hy
    refine (hQ s hs).lower x hx y ?_
    rcases lt_trichotomy (f y) (f x) with h₁ | h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr ⟨h₁, le_of_not_gt (fun h₂ =>
        hx' ((hQ t ht).lower y hy x (Or.inr ⟨h₁.symm, h₂.le⟩)))⟩
    · exact (hx' ((hQ t ht).lower y hy x (Or.inl h₁))).elim
  have hle := measureReal_mono (μ := μ) hh
  rw [(hQ t ht).mass, (hQ s hs).mass] at hle
  exact h.not_ge hle

theorem sun_lower_continuous {Q : ℝ → Set ℝ}
    (hQ : ∀ t ∈ Icc 0 (μ.real univ), SunLowerCut μ f t (Q t))
    {g : ℝ → ℝ} (hi : Integrable g μ) :
    ContinuousOn (fun t => ∫ x in Q t, g x ∂μ) (Icc 0 (μ.real univ)) := by
  let S := Icc 0 (μ.real univ)
  have hn := sun_lower_nested hQ
  intro t ht
  have hmax {u : ℝ} (hu : u ∈ S) : max t u ∈ S :=
    ⟨ht.1.trans (le_max_left _ _), max_le ht.2 hu.2⟩
  have aux (v : ℝ → ℝ) (hv : Continuous v) (he : v t = t)
      (hm : ∀ u ∈ S, v u ∈ S) (hle : ∀ u ∈ S, v u ≤ max t u) :
      Tendsto (fun u => ∫ x in Q (max t u) \ Q (v u), g x ∂μ) (𝓝[S] t) (𝓝 0) := by
    apply hi.tendsto_setIntegral_nhds_zero
    have hc : Continuous (fun u => ENNReal.ofReal (max t u - v u)) :=
      ENNReal.continuous_ofReal.comp (((continuous_const : Continuous (fun _ : ℝ => t)).max continuous_id).sub hv)
    have hl := hc.continuousWithinAt (s := S) (x := t)
    simp only [ContinuousWithinAt, he, max_self, sub_self, ENNReal.ofReal_zero] at hl
    refine Tendsto.congr' ?_ hl
    filter_upwards [self_mem_nhdsWithin] with u hu
    change ENNReal.ofReal (max t u - v u) = μ (Q (max t u) \ Q (v u))
    rw [← ofReal_measureReal (μ := μ) (s := Q (max t u) \ Q (v u)),
      measureReal_sdiff (hn (hm u hu) (hmax hu) (hle u hu)) (hQ _ (hm u hu)).meas,
      (hQ _ (hmax hu)).mass, (hQ _ (hm u hu)).mass]
  have h₁ := aux (fun _ => t) continuous_const rfl (fun _ _ => ht) (fun _ _ => le_max_left _ _)
  have h₂ := aux id continuous_id rfl (fun _ hu => hu) (fun _ _ => le_max_right _ _)
  have h := (tendsto_const_nhds (x := ∫ x in Q t, g x ∂μ)).add (h₁.sub h₂)
  rw [sub_zero, add_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [id_eq]
  rw [setIntegral_sdiff (hQ _ ht).meas hi.integrableOn (hn ht (hmax hu) (le_max_left _ _)),
    setIntegral_sdiff (hQ _ hu).meas hi.integrableOn (hn hu (hmax hu) (le_max_right _ _))]
  ring

#print axioms sun_quantile
#print axioms sun_lower_cut
#print axioms sun_lower_continuous

end SteklovOdd
