import Spine.Bridges.CriticalVelocityIntegrability
import Spine.Bridges.CriticalPhysical

namespace AttackOnStokes.Bridges.CriticalSpatialSynthesis

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalSmoothingTrace
open CriticalVelocityIntegrability CriticalPhysical Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace FourierTransform

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1300000

variable {d : ℕ} {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every polynomial frequency moment gives ordinary smooth inverse Fourier
synthesis, both for volume and for an embedded lattice with counting measure. -/
theorem smooth (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (emb : MeasurableEmbedding freq)
    (F : G → E) (hm : ∀ j : ℕ, Integrable (fun z => (1+‖freq z‖)^j * ‖F z‖) μ) :
    ContDiff ℝ ∞ (fouriermanSynthesis μ freq F) := by
  let g : EuclideanSpace ℝ (Fin d) → E := Function.extend freq F 0
  have he (z : G) : g (freq z) = F z := emb.injective.extend_apply _ _ _
  have normF : Integrable (fun z => ‖F z‖) μ := by simpa using hm 0
  have moments (j : ℕ) : Integrable (fun v => ‖v‖^j * ‖g v‖) (Measure.map freq μ) := by
    apply emb.integrable_map_iff.mpr
    simp only [Function.comp_def,he]
    apply (hm j).mono' ((emb.measurable.norm.pow_const j).aestronglyMeasurable.mul normF.aestronglyMeasurable)
    filter_upwards with z
    change ‖‖freq z‖^j * ‖F z‖‖ ≤ (1+‖freq z‖)^j * ‖F z‖
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr; linarith
  let L := innerSL ℝ (E := EuclideanSpace ℝ (Fin d))
  let V := VectorFourier.fourierIntegral 𝐞 (Measure.map freq μ) L.toLinearMap₁₂ g
  have hs : ContDiff ℝ ∞ V := VectorFourier.contDiff_fourierIntegral L (N := ⊤) (fun j _ => moments j)
  have eq (x : EuclideanSpace ℝ (Fin d)) : V (-x) = fouriermanSynthesis μ freq F x := by
    change (∫ v, 𝐞 (-(inner ℝ v (-x))) • g v ∂Measure.map freq μ) = _
    rw [emb.integral_map]
    simp only [inner_neg_right, neg_neg, he, fouriermanSynthesis]
  exact (funext eq) ▸ (hs.comp contDiff_id.neg : ContDiff ℝ ∞ (V ∘ fun x => -x))

theorem lattice_embedding : MeasurableEmbedding (latticeFrequency (d := d)) := by
  refine ⟨?_, measurable_of_countable _, fun s _ => (s.to_countable.image _).measurableSet⟩
  intro x y he
  funext i
  have hh := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) he
  exact_mod_cast (show (x i : ℝ) = (y i : ℝ) from hh)

/-- The physical Euclidean velocity synthesized from the true Hilbert trace
is smooth in the spatial variables at every positive time of every solution. -/
theorem euclidean_smooth (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Euclidean.m n) T)
    (hx : solves _ true (-(SpatialFlux.Euclidean.B n)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ ∞ (fouriermanSynthesis volume id
      (coefficients _ ((n:ℝ)/2) (trace _ hT x t))) := by
  apply smooth volume id (MeasurableEmbedding.id) _
  exact CriticalVelocityIntegrability.euclidean _ _ (by positivity)
    (CriticalInteriorPhysical.euclidean_slab n hT hν x hx t ht)

/-- Inhomogeneous trace coefficients extended by the zero mean mode before
ordinary Fourier synthesis on the periodic cover. -/
def periodicCoefficients (n : ℕ) (u : H (SpatialFlux.Periodic.m n false)) (k : Fin (n+2) → ℤ) :
    Velocity (n+2) :=
  if hk : k = 0 then 0 else coefficients _ ((n:ℝ)/2) u ⟨k,hk⟩

/-- The actual mean-zero velocity is spatially smooth everywhere on the real
cover at every positive time, with its native lattice normalization. -/
theorem periodic_smooth (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Periodic.m n false) T)
    (hx : solves _ true (-(SpatialFlux.Periodic.B n false)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ ∞ (fouriermanSynthesis Measure.count latticeFrequency
      (periodicCoefficients n (trace _ hT x t))) := by
  apply smooth _ _ lattice_embedding _
  intro j
  apply integrable_full_lattice _ (by simp [periodicCoefficients])
  have hi := periodic_sub false (trace _ hT x t) ((n:ℝ)/2) (by positivity)
    (CriticalInteriorPhysical.periodic_slab n false hT hν x hx t ht) j
  exact hi.congr (.of_forall fun k => by simp [periodicCoefficients,k.2])

/-- The full spatial momentum identity of the physical Euclidean graph,
with its normalized pressure and true weak time derivative, almost everywhere in time. -/
theorem euclidean_momentum (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Euclidean.m n) T)
    (hx : solves _ true (-(SpatialFlux.Euclidean.B n)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), PhysicalBalance volume id ν
      (SpatialFlux.Euclidean.raw n (mid _ x t)) (derivative _ ((n:ℝ)/2) x t)
      (CriticalPressure.Euclidean.pHat n (mid _ x t)) := by
  filter_upwards [CriticalPhysical.Euclidean.momentum n hT hν x hx,euclidean_middle n hT hν x hx] with t hp hm
  exact hp hm

/-- The corresponding physical momentum identity on the mean-zero torus. -/
theorem periodic_momentum (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Periodic.m n false) T)
    (hx : solves _ true (-(SpatialFlux.Periodic.B n false)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), PhysicalBalance Measure.count latticeFrequency ν
      (SpatialFlux.Periodic.raw n false (mid _ x t)) (CriticalPhysical.Periodic.rateModes n x t)
      (CriticalPressure.Periodic.pHat n (mid _ x t)) := by
  filter_upwards [CriticalPhysical.Periodic.momentum n hT hν x hx,periodic_middle n hT hν x hx] with t hp hm
  exact hp hm

#print axioms smooth
#print axioms euclidean_smooth
#print axioms periodic_smooth
#print axioms euclidean_momentum
#print axioms periodic_momentum
end
end AttackOnStokes.Bridges.CriticalSpatialSynthesis
