import Spine.Bridges.CriticalCoefficientTime
import Spine.Bridges.CriticalPositiveContinuity
import PriorityIdentities.FouriermanSynthesisCalculus

namespace AttackOnStokes.Bridges.CriticalSynthesisTime
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalCoefficientTime
open FourierTransform Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

section synthesis
variable (μ : Measure Ω) (freq : Ω → EuclideanSpace ℝ (Fin d)) (hfreq : Measurable freq) (x : EuclideanSpace ℝ (Fin d))
private def phase (ξ : Ω) : ℂ := 𝐞 (inner ℝ (freq ξ) x)

include hfreq

private theorem phase_mem : MemLp (phase freq x) ∞ μ := by
  apply memLp_top_of_bound _ 1 (Eventually.of_forall fun ξ => (Circle.norm_coe _).le)
  apply Measurable.aestronglyMeasurable
  simp_rw [Real.fourierChar_apply]
  fun_prop

/-- Physical inverse Fourier evaluation at x as a bounded real-linear map on
the actual L¹ Fourier velocity. -/
def synthesis : Lp (Velocity d) 1 μ →L[ℝ] Velocity d :=
  L1.integralCLM.comp ((ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity d)).holderL μ ∞ 1 1
    ((phase_mem μ freq hfreq x).toLp (phase freq x)))

theorem synthesis_apply (F : Lp (Velocity d) 1 μ) :
    synthesis μ freq hfreq x F = fouriermanSynthesis μ freq F x := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity d)
  let k := (phase_mem μ freq hfreq x).toLp (phase freq x)
  let f := L.holderL μ ∞ 1 1 k F
  change L1.integralCLM f = _
  rw [← L1.integral_eq,L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_holder (r:=1) k F,(phase_mem μ freq hfreq x).coeFn_toLp] with ξ h hk
  exact h.trans (by change k ξ • F ξ = _; rw [hk]; rfl)

/-- Differentiating the physical velocity at a fixed spatial point commutes with
Fourier synthesis of the strong L¹ time derivative. -/
theorem derivative {I : Set ℝ} {F : ℝ → Lp (Velocity d) 1 μ} {R : Lp (Velocity d) 1 μ}
    {t : ℝ} (hd : HasDerivWithinAt F R I t) :
    HasDerivWithinAt (fun z => fouriermanSynthesis μ freq (F z) x)
      (fouriermanSynthesis μ freq R x) I t := by
  simpa only [Function.comp_def,synthesis_apply] using
    (synthesis μ freq hfreq x).hasFDerivAt.comp_hasDerivWithinAt t hd
end synthesis

/-- On every positive compact interval of a solved native trajectory, the
continuous L¹ representative of its rate is the everywhere time derivative of its
physical Fourier coefficients, in all real Sobolev reweightings. -/
def SlabTime (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) : Prop :=
  ∀ {δ T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : Slab M T), solves M b (-B) hT hν p →
    0 < δ → δ < T → ∀ (s : ℝ) (F R : ℝ → L1Modes M), ContinuousOn R (Icc δ T) →
      (∀ t ∈ Icc δ T, ⇑(F t) =ᵐ[M.μ] coefficients M s (trace M hT p t)) →
      (∀ᵐ t ∂volume.restrict (Icc δ T), ⇑(R t) =ᵐ[M.μ] coefficients M (s-1) (p.1.2.2 t)) →
        ∀ t ∈ Icc δ T, HasDerivWithinAt F (R t) (Icc δ T) t

private theorem fromRadial (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M)
    (rad : CriticalPositiveContinuity.SlabUniform M b B (physical M b)) : SlabTime M b B := by
  intro δ T ν hT hν p sol hd hlt s F R cr hf hr
  obtain ⟨w,_,cw,hw⟩ := rad hT hν p sol hd hlt.le 2
  obtain ⟨u,cu,hu,_⟩ := CriticalTimeRegularity.continuousHighOn M b hT hd.le p w cw (fun t => (hw t).2)
  exact CriticalCoefficientTime.physicalTime M b hd.le hlt hT hν B p sol s u cu hu F R cr hf hr

theorem euclidean (n : ℕ) : SlabTime (FourierTrace.euclidean (n+2)) true (SpatialFlux.Euclidean.B n) :=
  fromRadial _ _ _ (CriticalPositiveContinuity.euclidean_slab n)

theorem periodic (n : ℕ) (hom : Bool) : SlabTime (FourierTrace.periodic (n+2) hom) (!hom) (SpatialFlux.Periodic.B n hom) :=
  fromRadial _ _ _ (CriticalPositiveContinuity.periodic_slab n hom)

#print axioms derivative
#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalSynthesisTime
