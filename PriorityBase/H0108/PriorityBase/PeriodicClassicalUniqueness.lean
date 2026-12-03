import ModifiedNSE.Periodic
import Spine.Bridges.PeriodicClassical

/-! Classical uniqueness for the quotient-torus solution predicate used by H0108. -/

namespace PriorityBase.PeriodicUniqueness
open ModifiedNSE ModifiedNSE.Periodic Set MeasureTheory Filter
open AttackOnStokes.Bridges.PeriodicClassical
open scoped ContDiff Topology
noncomputable section
variable {d : ℕ}

abbrev cover {E : Type*} (u : ℝ → Torus (d+1) → E) (z : ℝ × Space (d+1)) :=
  u z.1 (quotientPoint z.2)

private theorem onto (y : Torus (d+1)) : ∃ x, quotientPoint x = y := by
  choose v hv using (fun i => QuotientAddGroup.mk_surjective (y i))
  exact ⟨WithLp.toLp 2 v,funext hv⟩

private theorem directional (f : Torus (d+1) → ℝ)
    (hf : Differentiable ℝ (fun x : Space (d+1) => f (quotientPoint x)))
    (j : Fin (d+1)) (x : Space (d+1)) :
    coordinateDerivative f j (quotientPoint x) =
      fderiv ℝ (fun y => f (quotientPoint y)) x (coordinateVector j) := by
  let v : Space (d+1) := coordinateVector j
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hquot (r : ℝ) : quotientPoint (x+r • v) =
      Function.update (quotientPoint x) j (quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j <;> simp [v,coordinateVector,quotientPoint,hi]
  unfold coordinateDerivative
  simp_rw [← hquot]
  exact ((hf x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

private theorem periods {E : Type*} (f : ℝ → Torus (d+1) → E) {a b : ℝ} :
    UnitSpatialPeriodsOn (Icc a b) (cover f) := by
  intro t _ x i
  apply congrArg (f t)
  funext j
  by_cases h : i = j <;> simp [quotientPoint,coordinateVector,h]

private theorem slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus (d+1) → E} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hs : ContDiffOn ℝ ∞ (cover f) (Ico 0 T ×ˢ univ)) :
    ContDiff ℝ ∞ (fun x : Space (d+1) => f t (quotientPoint x)) :=
  contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht,mem_univ x⟩))

private theorem first {v : Physical.Field (d+1)} (hv : ContDiff ℝ ∞ (fun x => v (quotientPoint x)))
    (i j : Fin (d+1)) (x : Space (d+1)) :
    coordinateDerivative (fun y => v y i) j (quotientPoint x) =
      (fderiv ℝ (fun y => v (quotientPoint y)) x (coordinateVector j)) i :=
  (directional _ ((component_contDiff hv i).differentiable (by simp)) j x).trans
    (fderiv_component hv i x _)

private theorem second {v : Physical.Field (d+1)} (hv : ContDiff ℝ ∞ (fun x => v (quotientPoint x)))
    (i j : Fin (d+1)) (x : Space (d+1)) :
    coordinateDerivative (fun y => coordinateDerivative (fun z => v z i) j y) j (quotientPoint x) =
      (fderiv ℝ (fun y => fderiv ℝ (fun z => v (quotientPoint z)) y (coordinateVector j))
        x (coordinateVector j)) i := by
  have he : (fun y => coordinateDerivative (fun z => v z i) j (quotientPoint y)) =
      fun y => fderiv ℝ (fun z => v (quotientPoint z)) y (coordinateVector j) i := funext (first hv i j)
  have hc := spatial_partial_contDiff hv j
  have hs : Differentiable ℝ (fun y => coordinateDerivative (fun z => v z i) j (quotientPoint y)) := by
    rw [he]; exact (component_contDiff hc i).differentiable (by simp)
  rw [directional _ hs,he]
  exact fderiv_component hc i x _

private theorem divergence_cover {ν T t : ℝ} {a : Physical.Field (d+1)}
    {u : Physical.Velocity (d+1)} {p : Periodic.Pressure (d+1)} (h : ClassicalOn ν a u p T)
    (ht : t ∈ Ico 0 T) (x : Space (d+1)) : spatialDivergence (cover u) t x = 0 := by
  convert h.solenoidal t ht (quotientPoint x) using 1
  exact Finset.sum_congr rfl fun j _ => (first (slice ht h.smooth_velocity) j j x).symm

private theorem residual_cover {ν T t : ℝ} {a : Physical.Field (d+1)}
    {u : Physical.Velocity (d+1)} {p : Periodic.Pressure (d+1)} (h : ClassicalOn ν a u p T)
    (ht : t ∈ Ioo 0 T) (x : Space (d+1)) : navierStokesResidual ν (cover u) (cover p) t x = 0 := by
  have hc := slice ⟨ht.1.le,ht.2⟩ h.smooth_velocity
  have hp := slice ⟨ht.1.le,ht.2⟩ h.smooth_pressure
  have htD : DifferentiableAt ℝ (fun r => u r (quotientPoint x)) t :=
    ((h.smooth_velocity.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) univ_mem)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  ext i
  have he := h.equation t ⟨ht.1.le,ht.2⟩ (quotientPoint x) i
  have htime : derivWithin (fun r => u r (quotientPoint x) i) (Ici 0) t =
      temporalDerivative (cover u) t x i := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
    exact ((EuclideanSpace.proj i : Space (d+1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      htD.hasDerivAt).deriv
  have hadv : advection (cover u) t x i = ∑ j, u t (quotientPoint x) j *
      coordinateDerivative (fun y => u t y i) j (quotientPoint x) := by
    unfold advection spatialDerivative
    rw [← sum_coordinates (cover u (t,x)),map_sum]
    change (EuclideanSpace.proj i) (∑ j, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [first hc]
    simp [cover]
  have hg : pressureGradient (cover p) t x i =
      coordinateDerivative (p t) i (quotientPoint x) := by
    rw [directional _ (hp.differentiable (by simp))]
    unfold pressureGradient
    change (EuclideanSpace.proj i) (∑ j, _) = _
    rw [map_sum]
    simp [coordinateVector,PiLp.single_apply,cover]
  have hl : spatialLaplacian (cover u) t x i = ∑ j, coordinateDerivative
      (fun y => coordinateDerivative (fun z => u t z i) j y) j (quotientPoint x) := by
    unfold spatialLaplacian
    change (EuclideanSpace.proj i) (∑ j, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (second hc i j x).symm
  change temporalDerivative (cover u) t x i + advection (cover u) t x i -
    ν * spatialLaplacian (cover u) t x i + pressureGradient (cover p) t x i = 0
  rw [hadv,hl,hg,← htime]
  linarith

/-- Two native solutions with the same initial datum have the same velocity
on each common smooth half-open window. -/
theorem velocity_eq {ν T : ℝ} (hν : 0 ≤ ν) {a : Physical.Field (d+1)}
    {u v : Physical.Velocity (d+1)} {p q : Periodic.Pressure (d+1)}
    (hu : ClassicalOn ν a u p T) (hv : ClassicalOn ν a v q T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    u t = v t := by
  have sub : Icc 0 t ×ˢ (univ : Set (Space (d+1))) ⊆ Ico 0 T ×ˢ univ :=
    fun z hz => ⟨⟨hz.1.1,hz.1.2.trans_lt ht.2⟩,hz.2⟩
  have h := classical_uniqueness_on_Icc (f := 0) hν (hu.smooth_velocity.mono sub)
    (hv.smooth_velocity.mono sub) (hu.smooth_pressure.mono sub) (hv.smooth_pressure.mono sub)
    (periods u) (periods v) (periods p) (periods q)
    (fun s hs => divergence_cover hu ⟨hs.1.le,hs.2.trans ht.2⟩)
    (fun s hs => divergence_cover hv ⟨hs.1.le,hs.2.trans ht.2⟩)
    (fun s hs => residual_cover hu ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs => residual_cover hv ⟨hs.1,hs.2.trans ht.2⟩)
    (fun x => congrFun (hu.initial.trans hv.initial.symm) (quotientPoint x))
  funext y
  obtain ⟨x,rfl⟩ := onto y
  exact h t ⟨ht.1,le_rfl⟩ x


theorem continuous_of_cover {k : ℕ} {E : Type*} [TopologicalSpace E] {f : Torus k → E}
    (h : Continuous (fun x : Space k => f (quotientPoint x))) : Continuous f := by
  have circ : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap (fun _ : Fin k => circ)).continuous_comp_iff.mp
    (h.comp (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))

/-- Constant linear combinations preserve the physical data class on the torus. -/
theorem admissible_linearCombination {c a : Physical.Field (d+1)}
    (hc : Admissible c) (ha : Admissible a) (r s : ℝ) :
    Admissible (r • c + s • a) := by
  let C := fun x : Space (d+1) => c (quotientPoint x)
  let A := fun x : Space (d+1) => a (quotientPoint x)
  have combined : ContDiff ℝ ∞ (fun x => r • C x + s • A x) :=
    ((contDiff_const (c := r)).smul hc.1).add ((contDiff_const (c := s)).smul ha.1)
  refine ⟨combined, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := onto y
    have dC : DifferentiableAt ℝ C x := (hc.1.differentiable (by simp)) x
    have dA : DifferentiableAt ℝ A x := (ha.1.differentiable (by simp)) x
    have dx : fderiv ℝ (fun z => r • C z + s • A z) x =
        r • fderiv ℝ C x + s • fderiv ℝ A x := by
      exact ((dC.hasFDerivAt.const_smul r).add (dA.hasFDerivAt.const_smul s)).fderiv
    have div : divergence (r • c + s • a) (quotientPoint x) =
        r * divergence c (quotientPoint x) + s * divergence a (quotientPoint x) := by
      unfold divergence
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [first (v := r • c + s • a) combined, first hc.1, first ha.1]
      change (fderiv ℝ (fun z => r • C z + s • A z) x (coordinateVector i)) i = _
      rw [dx]
      rfl
    rw [div, hc.2.1, ha.2.1, mul_zero, mul_zero, add_zero]
  · have ic : Integrable c := (continuous_of_cover hc.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace c)
    have ia : Integrable a := (continuous_of_cover ha.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace a)
    have ir : Integrable (fun x => r • c x) := ic.smul r
    have is : Integrable (fun x => s • a x) := ia.smul s
    change (∫ x, r • c x + s • a x) = 0
    rw [integral_add ir is, integral_smul, integral_smul, hc.2.2, ha.2.2]
    simp

/-- The native zero-mean gauge also fixes the pressure, including at the initial time. -/
theorem pressure_eq {ν T : ℝ} (hν : 0 ≤ ν) {a : Physical.Field (d+1)}
    {u v : Physical.Velocity (d+1)} {p q : Periodic.Pressure (d+1)}
    (hu : ClassicalOn ν a u p T) (hv : ClassicalOn ν a v q T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    p t = q t := by
  have he := velocity_eq hν hu hv ht
  have hp := (slice ht hu.smooth_pressure)
  have hq := (slice ht hv.smooth_pressure)
  have hgrad (x : Space (d+1)) (j : Fin (d+1)) :
      fderiv ℝ (fun y => p t (quotientPoint y)) x (coordinateVector j) =
      fderiv ℝ (fun y => q t (quotientPoint y)) x (coordinateVector j) := by
    let y := quotientPoint x
    have hu' := hu.equation t ht y j
    have hv' := hv.equation t ht y j
    have htEq : (fun r => u r y j) =ᶠ[𝓝[Ici 0] t] (fun r => v r y j) := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with r hr hT
      exact congrArg (fun w : Physical.Field (d+1) => w y j) (velocity_eq hν hu hv ⟨hr,hT⟩)
    rw [htEq.derivWithin_eq_of_mem ht.1,he] at hu'
    rw [← directional _ (hp.differentiable (by simp)),← directional _ (hq.differentiable (by simp))]
    change coordinateDerivative (p t) j y = coordinateDerivative (q t) j y
    linarith
  let f := fun y : Space (d+1) => p t (quotientPoint y) - q t (quotientPoint y)
  have hd : Differentiable ℝ f := (hp.sub hq).differentiable (by simp)
  have hz (x : Space (d+1)) : fderiv ℝ f x = 0 := by
    ext1 v
    rw [fderiv_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [f]
    rw [fderiv_fun_sub ((hp.differentiable (by simp)) x) ((hq.differentiable (by simp)) x)]
    simp [hgrad x i]
  have const : (fun x => p t x - q t x) = fun _ => f 0 := by
    funext y
    obtain ⟨x,rfl⟩ := onto y
    exact is_const_of_fderiv_eq_zero hd hz x 0
  have hi {g : Torus (d+1) → ℝ} (hg : Continuous (fun x : Space (d+1) => g (quotientPoint x))) :
      Integrable g := (continuous_of_cover hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint := congrArg (fun g : Torus (d+1) → ℝ => ∫ x, g x) const
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by rw [AddCircle.measure_univ]; simp⟩
  have hvol : IsProbabilityMeasure (volume : Measure (Torus (d+1))) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (d+1) => (volume : Measure UnitAddCircle))))
  simp only [integral_sub (hi hp.continuous) (hi hq.continuous),hu.pressure_mean_zero t ht,
    hv.pressure_mean_zero t ht,sub_self,integral_const,probReal_univ,one_smul] at hint
  funext y
  exact sub_eq_zero.mp ((congrFun const y).trans hint.symm)

end
end PriorityBase.PeriodicUniqueness
