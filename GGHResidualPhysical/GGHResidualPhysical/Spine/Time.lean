import GGHResidualPhysical.Spine.Spatial

/-! # BX03. Integrated trace identities from countable real coordinates -/

noncomputable section
namespace GGHResidualPhysical.Scale
open Filter MeasureTheory Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {X : Scale S H W Z} {d m : ℕ} {P : Spatial X d m}

/-- Real scalar coordinates of the Fourier realization. Take real and imaginary
parts in each component and mode, weighted by λ^m. The adjacent orders use
the same coordinate divided or multiplied by λ. No time hypotheses occur. -/
structure Coordinates (P : Spatial X d m) (ι : Type) where
  e : ι → Z →L[ℝ] ℝ
  r : ι → ℝ
  nz : ∀ i, r i ≠ 0
  low : ∀ f, HasSum (fun i => (e i f / r i)^2) (‖f‖^2)
  mid : ∀ p, HasSum (fun i => (e i (X.incl p))^2) (‖p‖^2)
  high : ∀ u, HasSum (fun i => (r i * e i (X.D u))^2) (‖u‖^2)
  pair : ∀ f u, HasSum (fun i => e i f * e i (X.D u)) (P.pair f u)

private theorem component_ftc {x : ℝ} (hx : 0 ≤ x) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 x) (c : ℝ) :
    (∫ y in Ioc 0 x, 2 * (g y * (c + ∫ z in (0:ℝ)..y, g z))) =
      (c + ∫ z in (0:ℝ)..x, g z)^2 - c^2 := by
  let a := fun y => c + ∫ z in (0:ℝ)..y, g z
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 x :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 x) from
      contDiff_const.contDiffOn).absolutelyContinuousOnInterval
  have ha : AbsolutelyContinuousOnInterval a 0 x :=
    hc.add (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have h := (ha.mul ha).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hx] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hg.ae_hasDerivAt_integral] with y hy hy'
    have hm : y ∈ uIcc 0 x := by rw [uIcc_of_le hx]; exact Ioc_subset_Icc_self hy'
    have hd : HasDerivAt a (g y) y := (hy hm 0 (by simp)).const_add c
    rw [(hd.mul hd).deriv]
    dsimp [a]
    ring
  · simp [Pi.mul_apply, a, sq]

/-- Every strong path has its actual Z derivative as the L² witness. -/
theorem Strong.canonical {v : Trace H} {t : ℝ} (h : X.Strong t v) (ht : 0 ≤ t) :
    MemLp (deriv (X.chart.state v)) 2 (volume.restrict (Ioc 0 t)) ∧
    MemLp (X.chart.high v) 2 (volume.restrict (Ioc 0 t)) ∧
    (∀ᵐ y ∂volume.restrict (Ioc 0 t), X.D (X.chart.high v y) = X.incl (v.u y)) ∧
    ∀ x ∈ Icc 0 t, X.incl (v.u x) =
      X.incl (v.u 0) + ∫ y in (0:ℝ)..x, deriv (X.chart.state v) y := by
  obtain ⟨g, w, hg, hw, he, hp⟩ := h
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hg.integrable (by norm_num))
  have hd : deriv (X.chart.state v) =ᵐ[volume.restrict (Ioc 0 t)] g := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    have hn : ∀ᵐ y : ℝ ∂volume, y ≠ t := Measure.ae_ne volume t
    filter_upwards [hi.ae_hasDerivAt_integral, hn] with y hy hn' hyt
    have hm : y ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hyt
    have hh : X.chart.state v =ᶠ[𝓝 y] fun x => X.incl (v.u 0) + ∫ z in (0:ℝ)..x, g z := by
      filter_upwards [Ioo_mem_nhds hyt.1 (lt_of_le_of_ne hyt.2 hn')] with z hz
      exact hp z (Ioo_subset_Icc_self hz)
    exact hh.deriv_eq.trans (((hy hm 0 (by simp)).const_add (X.incl (v.u 0))).deriv)
  have hz : X.chart.high v =ᵐ[volume.restrict (Ioc 0 t)] w :=
    he.mono (fun _ hy => X.recover hy)
  refine ⟨hg.ae_eq hd.symm, hw.ae_eq hz.symm, ?_, ?_⟩
  · filter_upwards [he, hz] with y hy hy'
    rwa [hy']
  · intro x hx
    rw [hp x hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    exact congrArg (X.incl (v.u 0) + ·) (integral_congr_ae
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl) hd.symm))

namespace Coordinates
variable {ι : Type} [Countable ι] (R : Coordinates P ι)

include R in
theorem integrated {t : ℝ} (p : ℝ → H) (g : ℝ → Z) (w : ℝ → W)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 t)))
    (hw : MemLp w 2 (volume.restrict (Ioc 0 t)))
    (he : ∀ᵐ y ∂volume.restrict (Ioc 0 t), X.D (w y) = X.incl (p y))
    (hp : ∀ x ∈ Icc 0 t, X.incl (p x) = X.incl (p 0) + ∫ y in (0:ℝ)..x, g y) :
    Balance (fun x => ‖p x‖^2) (fun x => 2 * P.pair (g x) (w x)) t := by
  intro x hx
  let μ := volume.restrict (Ioc 0 x)
  have hm : μ ≤ volume.restrict (Ioc 0 t) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl
  have hg' := hg.mono_measure hm
  have hw' := hw.mono_measure hm
  have hnorm : Integrable (fun y => ‖g y‖^2 + ‖w y‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).mp hg').add
      ((memLp_two_iff_integrable_sq_norm hw'.aestronglyMeasurable).mp hw')
  let F := fun i y => 2 * (R.e i (g y) * R.e i (X.D (w y)))
  let M := fun i y => (R.e i (g y) / R.r i)^2 + (R.r i * R.e i (X.D (w y)))^2
  let f := fun y => 2 * P.pair (g y) (w y)
  have hF (i : ι) : AEStronglyMeasurable (F i) μ := by
    have hc : Continuous (fun z : Z × W => 2 * (R.e i z.1 * R.e i (X.D z.2))) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hg'.aestronglyMeasurable.prodMk hw'.aestronglyMeasurable)
  have hM (y : ℝ) : HasSum (fun i => M i y) (‖g y‖^2 + ‖w y‖^2) :=
    (R.low (g y)).add (R.high (w y))
  have hlim (y : ℝ) : HasSum (fun i => F i y) (f y) := (R.pair (g y) (w y)).mul_left 2
  have hB (i : ι) (y : ℝ) : ‖F i y‖ ≤ M i y := by
    let a := R.e i (g y) / R.r i
    let b := R.r i * R.e i (X.D (w y))
    have hab : F i y = 2 * (a*b) := by
      unfold F a b
      field_simp [R.nz i]
    rw [hab, Real.norm_eq_abs]
    change |2 * (a*b)| ≤ a^2 + b^2
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (a+b)], by nlinarith only [sq_nonneg (a-b)]⟩
  have hf : Integrable f μ := by
    have hc : Continuous (fun z : Z × W => 2 * P.pair z.1 z.2) := by fun_prop
    apply hnorm.mono' (hc.comp_aestronglyMeasurable
      (hg'.aestronglyMeasurable.prodMk hw'.aestronglyMeasurable))
    exact Eventually.of_forall fun y => (hlim y).norm_le_of_bounded (hM y) (fun i => hB i y)
  have hi : Integrable (fun y => ∑' i, M i y) μ := by
    simp_rw [fun y => (hM y).tsum_eq]
    exact hnorm
  have hsum : HasSum (fun i => ∫ y, F i y ∂μ) (∫ y, f y ∂μ) :=
    hasSum_integral_of_dominated_convergence M hF (fun i => Eventually.of_forall (hB i))
      (Eventually.of_forall fun y => (hM y).summable) hi (Eventually.of_forall hlim)
  have hi' : IntervalIntegrable g volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr (hg'.integrable (by norm_num))
  have hcoord (i : ι) : (∫ y, F i y ∂μ) =
      (R.e i (X.incl (p x)))^2 - (R.e i (X.incl (p 0)))^2 := by
    have hpt (y : ℝ) (hy : y ∈ Icc 0 x) : R.e i (X.incl (p y)) =
        R.e i (X.incl (p 0)) + ∫ z in (0:ℝ)..y, R.e i (g z) := by
      have hyi : IntervalIntegrable g volume 0 y := hi'.mono_set (by
        rw [uIcc_of_le hy.1, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hy.2)
      rw [hp y ⟨hy.1, hy.2.trans hx.2⟩, map_add, (R.e i).intervalIntegral_comp_comm hyi]
    have hgi : IntervalIntegrable (fun z => R.e i (g z)) volume 0 x :=
      ⟨(R.e i).integrable_comp hi'.1, (R.e i).integrable_comp hi'.2⟩
    rw [hpt x (right_mem_Icc.mpr hx.1)]
    refine Eq.trans (integral_congr_ae ?_) (component_ftc hx.1 hgi _)
    filter_upwards [ae_mono hm he, ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy hy'
    unfold F
    rw [hy, hpt y (Ioc_subset_Icc_self hy')]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr hf, ?_⟩
  rw [intervalIntegral.integral_of_le hx.1]
  change ‖p x‖^2 = ‖p 0‖^2 + ∫ y, f y ∂μ
  simp_rw [hcoord] at hsum
  exact (sub_eq_iff_eq_add'.mp (((R.mid (p x)).sub (R.mid (p 0))).unique hsum))

/-- No time identity is assumed. The second application subtracts the two
integral representations on their common prefix before applying BX03. -/
def forms (R : Coordinates P ι) : Forms X := P.forms
  (by
    intro t v hv x hx
    obtain ⟨hg, hw, he, hp⟩ := hv.canonical (hx.1.trans hx.2)
    exact R.integrated v.u _ _ hg hw he hp x hx)
  (by
    intro s t v w hv hw hst x hx
    have hs := hx.1.trans hx.2
    obtain ⟨gv, zv, ev, pv⟩ := hv.canonical (hs.trans hst)
    obtain ⟨gw, zw, ew, pw⟩ := hw.canonical hs
    have hm : volume.restrict (Ioc 0 s) ≤ volume.restrict (Ioc 0 t) :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl hst) le_rfl
    refine R.integrated (fun y => w.u y - v.u y) _ _
      (gw.sub (gv.mono_measure hm)) (zw.sub (zv.mono_measure hm)) ?_ ?_ x hx
    · filter_upwards [ew, ae_mono hm ev] with y hy hz
      simp only [Pi.sub_apply, map_sub, hy, hz]
    · intro y hy
      have hi : volume.restrict (Ioc 0 y) ≤ volume.restrict (Ioc 0 s) :=
        Measure.restrict_mono (Ioc_subset_Ioc le_rfl hy.2) le_rfl
      have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mpr
        ((gw.mono_measure hi).integrable (by norm_num))
      have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mpr
        ((gv.mono_measure (hi.trans hm)).integrable (by norm_num))
      simp only [Pi.sub_apply, map_sub, pw y hy, pv y ⟨hy.1, hy.2.trans hst⟩,
        intervalIntegral.integral_sub h₁ h₂]
      abel)

end Coordinates
end GGHResidualPhysical.Scale
end
