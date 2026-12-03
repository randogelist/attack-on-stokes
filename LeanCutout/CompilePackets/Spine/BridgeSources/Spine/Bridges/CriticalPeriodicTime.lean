import Spine.Bridges.CriticalSynthesisTime
import Spine.Bridges.CriticalVelocityFamilies

namespace AttackOnStokes.Bridges.CriticalPeriodicTime
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalVelocityFamilies
open scoped ENNReal Interval Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def subData (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) : Lp V 1 (Measure.count : Measure (Lattice d)) :=
  (memLp_one_iff_integrable.mpr (integrable_count_iff.mpr ((integrable_count_iff.mp
    (L1.integrable_coeFn v)).comp_injective (@Subtype.coe_injective _ (fun k : Fin d → ℤ => k ≠ 0))))).toLp _

omit [NormedSpace ℝ V] in
private theorem sub_apply (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (k : Lattice d) :
    subData v k = v k.val := Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) k

private def resLinear : Lp V 1 (Measure.count : Measure (Fin d → ℤ)) →ₗ[ℝ] Lp V 1 (Measure.count : Measure (Lattice d)) where
  toFun := subData
  map_add' v w := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    rw [sub_apply,Measure.ae_count_iff.mp (Lp.coeFn_add v w) k.val,
      Measure.ae_count_iff.mp (Lp.coeFn_add (subData v) (subData w)) k]
    change v k.val+w k.val = subData v k + subData w k
    rw [sub_apply,sub_apply]
  map_smul' c v := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    change subData (c • v) k = (c • subData v) k
    rw [sub_apply,Measure.ae_count_iff.mp (Lp.coeFn_smul c v) k.val,
      Measure.ae_count_iff.mp (Lp.coeFn_smul c (subData v)) k]
    change c • v k.val = c • subData v k
    rw [sub_apply]

/-- Restriction to nonzero Fourier frequencies as a contraction in L¹. -/
def restrictL1 : Lp V 1 (Measure.count : Measure (Fin d → ℤ)) →L[ℝ] Lp V 1 (Measure.count : Measure (Lattice d)) :=
  resLinear.mkContinuous 1 fun v => by
    change ‖subData v‖ ≤ 1 * ‖v‖
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,lintegral_count,lintegral_count]
    simp_rw [sub_apply]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective _

theorem restrictL1_apply (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (k : Lattice d) :
    restrictL1 v k = v k.val := sub_apply v k

private theorem recover (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (hv : v 0 = 0) : extendL1 (restrictL1 v) = v := by
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  rw [extendL1_apply]
  by_cases hk : k = 0
  · subst k; simpa [zeroExtend] using hv.symm
  · simp [zeroExtend,hk,restrictL1_apply]

private theorem sub_rep (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (f : Lattice d → V)
    (hv : ⇑v = zeroExtend f) : ⇑(restrictL1 v) =ᵐ[Measure.count] f :=
  Measure.ae_count_iff.mpr fun k => (restrictL1_apply v k).trans ((congrFun hv k.val).trans (dif_neg k.property))

private theorem recovered {f : Lattice d → V} (v : Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (hv : ⇑v = zeroExtend f) :
    extendL1 (restrictL1 v) = v := recover v ((congrFun hv 0).trans (dif_pos rfl))

private theorem liftFull {δ T : ℝ} (hlt : δ < T)
    (F R : ℝ → Lp V 1 (Measure.count : Measure (Fin d → ℤ))) (cr : ContinuousOn R (Icc δ T))
    (hf : ∀ t ∈ Icc δ T, extendL1 (restrictL1 (F t)) = F t)
    (hr : (fun t => extendL1 (restrictL1 (R t))) =ᵐ[volume.restrict (Icc δ T)] R)
    (deriv : ∀ t ∈ Icc δ T, HasDerivWithinAt (fun z => restrictL1 (F z)) (restrictL1 (R t)) (Icc δ T) t) :
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t := by
  let L := restrictL1 (V:=V) (d:=d)
  let A := extendL1 (E:=V) (d:=d)
  have every := Measure.eqOn_of_ae_eq (μ:=volume) hr (A.continuous.comp_continuousOn (L.continuous.comp_continuousOn cr)) cr
    (by rw [interior_Icc,closure_Ioo hlt.ne])
  intro t ht
  have h := A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (deriv t ht)
  rw [← every ht]
  exact h.congr (fun z hz => (hf z hz).symm) (hf t ht).symm

/-- Time differentiation on the full integer lattice used by the physical
convolution, including its constant mode. The continuous representative of the
rate need agree with the native rate only for almost every time. -/
def FullTime (M : Model d (Lattice d)) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) : Prop :=
  ∀ {δ T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : Slab M T), solves M b (-B) hT hν p →
    0 < δ → δ < T → ∀ (s : ℝ)
    (F R : ℝ → Lp (Velocity d) 1 (Measure.count : Measure (Fin d → ℤ))), ContinuousOn R (Icc δ T) →
    (∀ t ∈ Icc δ T, ⇑(F t) = zeroExtend (coefficients M s (trace M hT p t))) →
    (∀ᵐ t ∂volume.restrict (Icc δ T), ⇑(R t) = zeroExtend (coefficients M (s-1) (p.1.2.2 t))) →
    ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t

theorem full (n : ℕ) (hom : Bool) : FullTime (FourierTrace.periodic (n+2) hom) (!hom) (SpatialFlux.Periodic.B n hom) := by
  intro δ T ν hT hν p sol hd hlt s F R cr hf hr
  let L := restrictL1 (V:=Velocity (n+2)) (d:=n+2)
  apply liftFull hlt F R cr (fun t ht => recovered (F t) (hf t ht)) (hr.mono fun t ht => recovered (R t) ht)
  exact CriticalSynthesisTime.periodic n hom hT hν p sol hd hlt s (fun t => L (F t)) (fun t => L (R t))
    (L.continuous.comp_continuousOn cr) (fun t ht => sub_rep (F t) _ (hf t ht)) (hr.mono fun t ht => sub_rep (R t) _ ht)

#print axioms restrictL1
#print axioms full
end
end AttackOnStokes.Bridges.CriticalPeriodicTime
