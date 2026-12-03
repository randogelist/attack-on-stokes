import Spine.Bridges.M9_8

/-! # M9.8 · Physical comparison near the terminal time

On every terminal time interval the velocity discrepancy between an allowed
corrected lift and a global smooth competitor exceeds any fixed threshold on
a set of positive spacetime volume. The estimate uses the pinned compact core
of the native seed. -/

namespace AttackOnStokes.Bridges.M9_8

noncomputable section

open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology

variable {k : ℕ}

private theorem localized_continuousOn {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : Continuous χ) :
    ContinuousOn (localized χ u) (pretime k) := by
  obtain ⟨hseed, _, _⟩ := hsource
  have hbase : ContinuousOn (fun q : ℝ × XY k => u (q.1,q.2.1)) (pretime k) := by
    apply hseed.velocity_smooth.continuousOn.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
    exact fun _ hq => ⟨⟨hq.1.1.le,hq.1.2⟩,trivial⟩
  exact (((hχ.comp (continuous_snd.comp continuous_snd)).continuousOn.smul hbase).prodMk
      continuousOn_const)

private theorem discrepancy_witness {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ}
    (h0 : χ 0 = 1) {c : Correction k} (hc : allowed c)
    {G : VF k} (v : Competitor ν G) {s : ℝ} (hs : s ∈ Ico 0 1) (M : ℝ) :
    ∃ t ∈ Ioo s 1, ∃ x : X, M < ‖(localized χ u + c.h) (t,x,0) - v.v (t,x,0)‖ := by
  obtain ⟨hseed, rest, hi⟩ := hsource
  obtain ⟨L, hL, hblow⟩ := (M9_4R.nativeSeed hν hseed rest hi).terminal_blowup
  have htrace : ContinuousOn (fun z : ℝ × X => v.v (z.1,z.2,0)) (Icc 0 1 ×ˢ L) := by
    apply v.velocity_smooth.continuousOn.comp
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn)
    exact fun _ hz => ⟨hz.1.1,trivial⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn htrace
  obtain ⟨t,htt,x,hx,hu⟩ := hblow s hs (|M| + |B|) (by positivity)
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt htt.1,htt.2⟩
  let z : ℝ × XY k := (t,x,0)
  obtain ⟨r, hr, hcore⟩ := hc.2.2.2.2
  have hcorrect : (localized χ u + c.h) z = (u (t,x),0) := by
    change localized χ u (t,x,0) + c.h (t,x,0) = _
    rw [localized_core h0, hcore t ht x 0 (by simpa using hr), add_zero]
  have hv : ‖v.v z‖ ≤ |B| :=
    (hB (t,x) ⟨⟨ht.1.le,ht.2.le⟩,hx⟩).trans (le_abs_self _)
  have hlarge : M < ‖(localized χ u + c.h) z - v.v z‖ := by
    have H := norm_sub_le ((localized χ u + c.h) z - v.v z) (-v.v z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at H
    have he : ‖(localized χ u + c.h) z‖ = ‖u (t,x)‖ := by
      rw [hcorrect, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [he] at H
    change |M| + |B| < ‖u (t,x)‖ at hu
    linarith [le_abs_self M]
  exact ⟨t,htt,x,hlarge⟩

theorem competitor_discrepancy_positive_volume {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ}
    (hχ : Continuous χ) (h0 : χ 0 = 1) {c : Correction k} (hc : allowed c)
    {G : VF k} (v : Competitor ν G) {s : ℝ} (hs : s ∈ Ico 0 1) (M : ℝ) :
    0 < (volume.prod (volume.prod volume))
      {z : ℝ × XY k | z.1 ∈ Ioo s 1 ∧ M < ‖(localized χ u + c.h) z - v.v z‖} := by
  obtain ⟨t,htt,x,hlarge⟩ := discrepancy_witness hν hsource h0 hc v hs M
  let z : ℝ × XY k := (t,x,0)
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt htt.1,htt.2⟩
  have hz : pretime k ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩
  have hlift := localized_continuousOn hsource hχ
  have hcomp : ContinuousOn v.v (pretime k) :=
    v.velocity_smooth.continuousOn.mono (fun _ hq => ⟨hq.1.1.le,trivial⟩)
  have hdiff : ContinuousAt (fun q => ‖(localized χ u + c.h) q - v.v q‖) z :=
    (((hlift.add hc.1.continuousOn).sub hcomp).norm).continuousAt hz
  apply Measure.measure_pos_of_mem_nhds (volume.prod (volume.prod volume)) (x := z)
  have hwindow : (Prod.fst ⁻¹' Ioo s 1 : Set (ℝ × XY k)) ∈ 𝓝 z :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds (show z.1 ∈ Ioo s 1 from htt)
  exact inter_mem hwindow (hdiff (Ioi_mem_nhds hlarge))

private theorem component_memLp {a : XY k → XY k} (ha : Continuous a)
    (hi : Integrable (fun z => ‖(a z).1‖^2 + ‖(a z).2‖^2) (volume.prod volume)) :
    MemLp (fun z => (a z).1) 2 (volume.prod volume) ∧
      MemLp (fun z => (a z).2) 2 (volume.prod volume) := by
  constructor
  · apply (memLp_two_iff_integrable_sq_norm ha.fst.aestronglyMeasurable).2
    apply hi.mono' (ha.fst.norm.pow 2).aestronglyMeasurable
    exact .of_forall fun z => by simp
  · apply (memLp_two_iff_integrable_sq_norm ha.snd.aestronglyMeasurable).2
    apply hi.mono' (ha.snd.norm.pow 2).aestronglyMeasurable
    exact .of_forall fun z => by simp

/-- At arbitrarily late times the physical relative kinetic energy is strictly
positive. Its integrability follows from the three physical finite-energy
bounds for the seed lift, correction, and competitor. -/
theorem cofinal_positive_relative_energy {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) (h0 : χ 0 = 1)
    {c : Correction k} (hc : allowed c) {G : VF k} (v : Competitor ν G) {s : ℝ}
    (hs : s ∈ Ico 0 1) : ∃ t ∈ Ioo s 1, 0 < productEnergy (localized χ u + c.h - v.v) t := by
  obtain ⟨t,htt,x,hx⟩ := discrepancy_witness hν hsource h0 hc v hs 0
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt htt.1,htt.2⟩
  let A := localized χ u
  let W := A + c.h - v.v
  have slice {a : VF k} (ha : ContinuousOn a (pretime k)) : Continuous (fun z => a (t,z)) :=
    ha.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have ha := slice (localized_continuousOn hsource hχ.continuous)
  have hcorr := slice hc.1.continuousOn
  have hv := slice (v.velocity_smooth.continuousOn.mono
    (show pretime k ⊆ Ici (0 : ℝ) ×ˢ univ from fun _ hq => ⟨hq.1.1.le,trivial⟩))
  obtain ⟨hseed, rest, hi⟩ := hsource
  obtain ⟨_, _, hfinite⟩ := (M9_4R.nativeSeed hν hseed rest hi).bounded_energy
  obtain ⟨a₁,a₂⟩ := component_memLp ha
    (localized_integrable hχ hcompact (hfinite t ⟨ht.1.le,ht.2⟩).1)
  obtain ⟨c₁,c₂⟩ := component_memLp hcorr (hc.2.2.2.1 t ht)
  obtain ⟨_, hvfinite⟩ := v.finite_energy
  obtain ⟨v₁,v₂⟩ := component_memLp hv (hvfinite t ht.1.le).2
  have m₁ : MemLp (fun z => (W (t,z)).1) 2 (volume.prod volume) := (a₁.add c₁).sub v₁
  have m₂ : MemLp (fun z => (W (t,z)).2) 2 (volume.prod volume) := (a₂.add c₂).sub v₂
  have hcont : Continuous (fun z => W (t,z)) := (ha.add hcorr).sub hv
  let e (z : XY k) := ‖(W (t,z)).1‖^2 + ‖(W (t,z)).2‖^2
  have he : Continuous e := (hcont.fst.norm.pow 2).add (hcont.snd.norm.pow 2)
  have eint : Integrable e (volume.prod volume) :=
    ((memLp_two_iff_integrable_sq_norm m₁.aestronglyMeasurable).1 m₁).add
      ((memLp_two_iff_integrable_sq_norm m₂.aestronglyMeasurable).1 m₂)
  have epos (z : XY k) : 0 ≤ e z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨t,htt,lt_of_le_of_ne (integral_nonneg epos) ?_⟩
  intro hzero
  have hae := (integral_eq_zero_iff_of_nonneg epos eint).mp hzero.symm
  have hall := (Continuous.ae_eq_iff_eq (volume.prod volume) he continuous_const).mp hae
  have heq : ‖(W (t,x,0)).1‖^2 + ‖(W (t,x,0)).2‖^2 = 0 := congrFun hall (x,0)
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp heq
  have hz : W (t,x,0) = 0 := Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h₁))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))
  exact (norm_pos_iff.mp hx) hz

/-- A relative-energy differential inequality on each strict preterminal
interval. The rate bound can depend on the interval and the competitor. -/
def PrefixEnergyEstimate (U V : VF k) : Prop :=
  let E := productEnergy (U - V)
  ∀ T ∈ Ioo (0 : ℝ) 1, ContinuousOn E (Icc 0 T) ∧
    ∃ B : ℝ, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t ∧ deriv E t ≤ B * E t

theorem excludes_competitor_of_energy_estimate {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) (h0 : χ 0 = 1)
    {c : Correction k} (hc : allowed c) (htrace : ∀ z, c.h (0,z) = 0)
    {G : VF k} (v : Competitor ν G) :
    ¬ PrefixEnergyEstimate (localized χ u + c.h) v.v := by
  intro hest
  obtain ⟨T,hT,hpos⟩ := cofinal_positive_relative_energy hν hsource hχ hcompact h0 hc v
    (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  let W := localized χ u + c.h - v.v
  have hinit (z : XY k) : W (0,z) = 0 := by
    have hu : u (0,z.1) = 0 := (hsource.2.1 0 (by norm_num) z.1).1
    change localized χ u (0,z) + c.h (0,z) - v.v (0,z) = 0
    simp [localized, hu, htrace, v.trace_zero]
  have hE : productEnergy W 0 = 0 := by simp [productEnergy,hinit]
  obtain ⟨hcont,B,hB⟩ := hest T hT
  have hnonneg (t : ℝ) : 0 ≤ productEnergy W t :=
    integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hz := gronwall_zero hT.1.le hcont hE (fun t _ => hnonneg t)
    (fun t ht => ((hB t ht).1).hasDerivAt) (fun t ht => (hB t ht).2) T ⟨hT.1.le,le_rfl⟩
  exact hpos.ne' hz

/-- A single collar correction with zero initial trace and the relative-energy
estimate against smooth solutions of its extended force suffices for the
registered target. The hypotheses keep the two remaining analytic tasks explicit. -/
theorem fullTarget_of_collar_energy_estimate {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (hnear : χ =ᶠ[𝓝 0] fun _ => 1) {c : Correction k} (hc : allowed c)
    (htrace : ∀ z, c.h (0,z) = 0) (hcancel : cancels ν u p χ c)
    (hestimate : ∀ G, extendsOn ν u p χ c G → ∀ v : Competitor ν G,
      PrefixEnergyEstimate (localized χ u + c.h) v.v)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) : fullTarget (flatContext ν u f p χ t x) := by
  obtain ⟨G,hG⟩ := (localizedConclusion hν hsource hχ hcompact hnear ht x).2.2.2 c hc hcancel
  refine ⟨c,hc,hcancel,⟨G,hG⟩,?_,G,hG,?_⟩
  · intro r hr a
    obtain ⟨ρ,hρ,hcore⟩ := hc.2.2.2.2
    change localized χ u (r,a,0) + c.h (r,a,0) = _
    rw [localized_core hnear.self_of_nhds, hcore r hr a 0 (by simpa using hρ), add_zero]
  · rintro ⟨v⟩
    exact excludes_competitor_of_energy_estimate hν hsource hχ hcompact hnear.self_of_nhds hc
      htrace v (hestimate G hG v)

end

end AttackOnStokes.Bridges.M9_8
