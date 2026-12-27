import MMSMPhysical.LocalNative.Deterministic.Spine.Spatial
import MMSMPhysical.LocalNative.Deterministic.Spine.Whole
import Mathlib.MeasureTheory.Group.Measure

/-!
Whole-space competitors. A uniform one-order tail bound and bounded
finite-band transforms suffice to pass from the physical L² path to
the high path. Only the finite-band spatial identity is used for the
force. The original pressure is compared using the physical L² gauge.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore Band
variable {d : ℕ} {ν : MMSM.RealViscosity}

/-- All competitor tests are pointwise in time. The transform acts on
the actual L² velocity and on the pressure-normalized physical force. -/
structure WholeEquations (hd : 2 ≤ d) (P : ProductFacts (angular d))
    (ν : MMSM.RealViscosity) : Prop where
  transform : WholeTransform d
  competitors : ∀ (a : WholeCore d) (u : Euclidean.Velocity d) (p : Euclidean.Pressure d)
    (H : ℝ), Euclidean.Evolution ν.val (wholeInput a) u p (ENNReal.ofReal H) →
    ∀ R ∈ Ioo (0 : ℝ) H, ∃ z : ℝ → (angular d).X,
    (∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore ∧ wholeVelocity (z t) = u t) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R, ‖(angular d).higher 1 (z t)‖ ≤ C) ∧
    ∀ n : ℕ, ∃ L : PhysicalL2 d →L[ℝ] (angular d).X,
      (∀ t ∈ Icc (0 : ℝ) R, L (classOn H u t) = B (angular d) n (z t)) ∧
      ∀ t ∈ Ioo (0 : ℝ) R,
        twice (angular d) (L (forceClass ν.val H u t)) =
          B (angular d) n ((-ν.val) • (z t - twice (angular d) (z t)) + forcing P z t)

namespace WholeEquations

private theorem gauge_unique (hd : 2 ≤ d) {f g : Euclidean.Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (f₂ : MemLp f 2 volume)
    (g₂ : MemLp g 2 volume) (he : Euclidean.gradient f = Euclidean.gradient g) : g = f := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let c := g 0 - f 0
  have hc : g = fun x => f x + c := by
    refine eq_of_fderiv_eq (hg.differentiable (by simp))
      ((hf.differentiable (by simp)).add differentiable_const) ?_ (0 : Euclidean.Space d) (by unfold c; ring)
    intro x
    rw [fderiv_add_const]
    apply ContinuousLinearMap.ext
    intro y
    have split : (∑ i : Fin d, y i • Euclidean.basis i) = y := by
      ext k
      change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : Euclidean.Space d →L[ℝ] ℝ)
        (∑ i : Fin d, y i • Euclidean.basis i) = y k
      rw [map_sum]
      simp [Euclidean.basis, PiLp.smul_apply, EuclideanSpace.single_apply]
    rw [← split, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    exact congrArg (fun z : Euclidean.Space d => y i • z i) (congrFun he.symm x)
  have hm : MemLp (fun _ : Euclidean.Space d => c) 2 volume := by
    apply (g₂.sub f₂).ae_eq
    exact .of_forall fun x => by
      change g x - f x = c
      rw [congrFun hc x]
      abel
  have hi : (volume : Measure (Euclidean.Space d)) univ = ∞ :=
    measure_univ_of_isAddLeftInvariant volume
  have hz : c = 0 := ((memLp_const_iff (p := 2) (by norm_num) (by norm_num)).mp hm).resolve_right
    (not_lt_of_ge hi.ge)
  simpa only [hz, add_zero] using hc

private theorem tail {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    dist x (E (angular d) n x) ≤ (n : ℝ)⁻¹ * ‖(angular d).higher 1 x‖ := by
  rw [dist_eq_norm]
  apply (angular d).scale_bound _ _ (inv_nonneg.mpr hn.le)
  filter_upwards [e_ae (angular d) n x, higher_spec (angular d) hx 1,
    Lp.coeFn_sub x.val (E (angular d) n x).val] with k he hh hs
  change ‖(x.val - (E (angular d) n x).val) k‖ ≤ _
  rw [hs, Pi.sub_apply, he, hh, Chart.higherRaw, pow_one]
  by_cases hk : (angular d).bessel k ≤ n
  · simp only [cut, if_pos hk, one_smul, sub_self, norm_zero]
    positivity
  · simp only [cut, if_neg hk, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg ((angular d).bessel_pos k).le]
    rw [le_inv_mul_iff₀ hn]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) (norm_nonneg _)

private theorem band_cont {z : ℝ → (angular d).X} {I : Set ℝ}
    (hz : ∀ t ∈ I, z t ∈ (angular d).smoothCore)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ‖(angular d).higher 1 (z t)‖ ≤ C)
    (hc : ∀ n : ℕ, ContinuousOn (fun t => B (angular d) n (z t)) I) :
    ContinuousOn z I := by
  obtain ⟨C,hC,hb⟩ := hb
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε/3))
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let v := fun r => E (angular d) n (z r)
  have he (r : ℝ) (hr : r ∈ I) : dist (z r) (v r) < ε/3 := by
    apply lt_of_le_of_lt (tail (hz r hr) hp)
    rw [inv_mul_lt_iff₀ hp]
    exact (hb r hr).trans_lt ((div_lt_iff₀ hε').mp hn)
  have cv : ContinuousOn v I := by
    apply ((angular d).lower.continuous.comp_continuousOn (hc n)).congr
    exact fun r _ => (JB (angular d) n (z r)).symm
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (cv t ht) _ hε'] with r hr hrt
  have hlast : dist (v t) (z t) < ε/3 := by rw [dist_comm]; exact he t ht
  linarith [dist_triangle (z r) (v r) (z t), dist_triangle (v r) (v t) (z t), he r hr]

variable {P : ProductFacts (angular d)} {hd : 2 ≤ d}
  {a : WholeCore d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d} {H R : ℝ}

private theorem prefix (h : WholeEquations hd P ν) (W : WholeFacts)
    (sol : Euclidean.Evolution ν.val (wholeInput a) u p (ENNReal.ofReal H))
    (hR : R ∈ Ioo (0 : ℝ) H) :
    let z := fun r => (wholeModel d hd).high (u r)
    ContinuousOn z (Icc 0 R) ∧ ∀ t ∈ Ioo (0 : ℝ) R, Rate (angular d) ν z (forcing P z) t := by
  let z := fun r => (wholeModel d hd).high (u r)
  obtain ⟨y,hy,hb,hl⟩ := h.competitors a u p H sol R hR
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : z r = y r := by
    change (wholeModel d hd).high (u r) = _
    rw [← (hy r hr).2]
    change (angular d).raise ((wholeModel d hd).lift ((wholeModel d hd).velocity (y r))) = _
    rw [(whole_core hd h.transform _ (hy r hr).1).1, raise_bridge]
  have hH := hR.1.trans hR.2
  have e := W.estimates hd ν.property hH sol
  have hc := (e.weakTrace hH sol (W.dense hd)).continuous
  have cy : ContinuousOn y (Icc 0 R) := by
    apply band_cont (fun r hr => (hy r hr).1) hb
    intro n
    obtain ⟨L,ha,-⟩ := hl n
    exact (L.continuous.comp_continuousOn
      (hc.mono (fun _ hr => ⟨hr.1, hr.2.trans_lt hR.2⟩))).congr (fun r hr => (ha r hr).symm)
  have cz : ContinuousOn z (Icc 0 R) := cy.congr he
  refine ⟨cz, ?_⟩
  let M := angular d
  let F := fun t => (-ν.val) • (z t - twice M (z t)) + forcing P z t
  have cf : ContinuousOn F (Icc 0 R) :=
    ((cz.sub ((twice M).continuous.comp_continuousOn cz)).const_smul _).add (forcing_cont cz)
  have test (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
      HasDerivAt (fun t => B M n (twice M (z t))) (B M n (F r)) r := by
    obtain ⟨L,ha,hf⟩ := hl n
    have dh := (e.strong hH sol (W.dense hd) r ⟨hr.1.le, hr.2.trans hR.2⟩).hasDerivAt
      (Ici_mem_nhds hr.1)
    have hL := (twice M).hasFDerivAt.comp_hasDerivAt r (L.hasFDerivAt.comp_hasDerivAt r dh)
    have hforce : twice M (L (forceClass ν.val H u r)) = B M n (F r) := by
      dsimp only [F, forcing]
      rw [he r ⟨hr.1.le, hr.2.le⟩]
      exact hf r hr
    apply (hL.congr_deriv hforce).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht
    change B M n (twice M (z t)) = twice M (L (classOn H u t))
    rw [ha t ht, he t ht]
    exact (twice_comm M (weight M n) (y t)).symm
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) :
      twice M (z t) = twice M (z 0) + ∫ r in (0 : ℝ)..t, F r := by
    have ci := cf.mono (show Icc 0 t ⊆ Icc 0 R from fun _ hr => ⟨hr.1,hr.2.trans ht.2⟩)
    have cc := cz.mono (show Icc 0 t ⊆ Icc 0 R from fun _ hr => ⟨hr.1,hr.2.trans ht.2⟩)
    apply band_ext
    intro n
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((B M n).continuous.comp_continuousOn ((twice M).continuous.comp_continuousOn cc))
      (fun r hr => test n r ⟨hr.1,hr.2.trans_le ht.2⟩)
      (((B M n).continuous.comp_continuousOn ci).intervalIntegrable_of_Icc ht.1)
    rw [map_add, ← (B M n).intervalIntegral_comp_comm (ci.intervalIntegrable_of_Icc ht.1), eq]
    abel
  intro t ht
  have hm := Icc_mem_nhds ht.1 ht.2
  have ci := cf.mono (show Icc 0 t ⊆ Icc 0 R from fun _ hr => ⟨hr.1,hr.2.trans ht.2.le⟩)
  have dh := intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable_of_Icc ht.1.le)
    ((cf.aestronglyMeasurable measurableSet_Icc).stronglyMeasurableAtFilter_of_mem hm)
    (cf.continuousAt hm)
  exact (dh.const_add (twice M (z 0))).congr_of_eventuallyEq
    (show (fun r => twice M (z r)) =ᶠ[𝓝 t] _ from
      Filter.eventually_of_mem hm (fun r hr => hi r hr))

end WholeEquations

theorem wholeSlices (hd : 2 ≤ d) (P : ProductFacts (angular d)) (ν : MMSM.RealViscosity)
    (W : WholeFacts) (h : WholeEquations hd P ν) : SliceFacts (wholeModel d hd) P ν where
  represented := by
    intro a u p H sol t ht
    obtain ⟨R,htR,hRH⟩ := exists_between ht.2
    obtain ⟨z,hz,-,-⟩ := h.competitors a u p H sol R ⟨ht.1.trans_lt htR,hRH⟩
    exact ⟨z t,hz t ⟨ht.1,htR.le⟩⟩
  pressure := by
    intro a u p H sol gauge t ht
    change Euclidean.Evolution ν.val (wholeInput (d := d) a) u p (ENNReal.ofReal H) at sol
    have hH := ht.1.trans_lt ht.2
    have e := W.estimates hd ν.property hH sol
    have hp : ContDiff ℝ ∞ (p t) := sol.pressure_smooth.comp_contDiff
      (show ContDiff ℝ ∞ (fun x : Euclidean.Space d => (t,x)) from contDiff_const.prodMk contDiff_id)
      (fun _ => active_of_time hH ht)
    have hg : ∀ r ∈ Ico (0 : ℝ) H, MemLp (p r) 2 volume := gauge
    exact WholeEquations.gauge_unique hd hp (e.slices t ht).spatial (hg t ht)
      (e.slices t ht).pressure_mem (e.gradients hH sol (W.dense hd) ht)
  continuous := by
    intro a u p H sol t ht
    obtain ⟨R,htR,hRH⟩ := exists_between ht.2
    have hc := (WholeEquations.prefix (a := a) (u := u) (p := p) (H := H) h W sol
      (show R ∈ Ioo (0 : ℝ) H from ⟨ht.1.trans_lt htR,hRH⟩)).1
    apply (hc t ⟨ht.1,htR.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
      with r hr hlt
    exact ⟨hr.1,le_of_lt hlt⟩
  tested := by
    intro a u p H sol t ht
    obtain ⟨R,htR,hRH⟩ := exists_between ht.2
    exact (WholeEquations.prefix (a := a) (u := u) (p := p) (H := H) h W sol
      (show R ∈ Ioo (0 : ℝ) H from ⟨ht.1.trans htR,hRH⟩)).2 t ⟨ht.1,htR⟩

end MMSMPhysical.LocalNative.Deterministic
end
