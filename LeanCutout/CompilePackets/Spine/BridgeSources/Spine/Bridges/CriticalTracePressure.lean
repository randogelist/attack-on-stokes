import Spine.Bridges.CriticalPhysicalReality
import Spine.Bridges.CriticalSpatialSynthesis

namespace AttackOnStokes.Bridges.CriticalTracePressure
open MeasureTheory Set Filter FourierTrace FourierProjection StokesSpectrum CriticalEndpoint
open CriticalPressure CriticalPhysical CriticalPhysicalReality CriticalVelocityIntegrability
open Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace ComplexConjugate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 750000

variable {d : ℕ} {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
  (μ : Measure G) [SFinite μ] [BorelSpace G] [SecondCountableTopology G]
  [μ.IsNegInvariant] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]

/-- Scalar Fourier pressure of the actual velocity coefficients of a time slice. -/
def modes (k : G → Velocity d) (f : G → Velocity d) (z : G) : ℂ :=
  pressure (k z) (divergence μ k f f z)

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
theorem modes_congr (k : G → Velocity d) {f g : G → Velocity d} (eq : f =ᵐ[μ] g) :
    modes μ k f = modes μ k g := by
  funext z
  unfold modes divergence
  congr 1
  apply integral_congr_ae
  have pres : MeasurePreserving (fun y => z-y) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
  filter_upwards [eq,pres.quasiMeasurePreserving.ae eq] with y he hsub
  change f (z-y) = g (z-y) at hsub
  rw [he,hsub]

theorem smooth (freq : G → EuclideanSpace ℝ (Fin d)) (emb : MeasurableEmbedding freq)
    (sub : ∀ a b, freq (a-b) = freq a-freq b) (k : G → Velocity d) (hk : Measurable k)
    (f : G → Velocity d) (hf : MemLp f 2 μ)
    (mom : ∀ j : ℕ, Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖f ξ‖) μ) (c : ℂ) :
    ContDiff ℝ ∞ (fun x => fouriermanSynthesis μ freq (modes μ k f) x - c) := by
  apply ContDiff.sub _ contDiff_const
  apply CriticalSpatialSynthesis.smooth μ freq emb
  exact raw_pressure_weighted μ freq emb.measurable sub k hk f hf mom

namespace Euclidean
open SpatialFlux.Euclidean
variable (n : ℕ)

abbrev profile (q : H (m n)) := coefficients (m n) ((n:ℝ)/2) q

/-- Every positive-time Hilbert trace of the actual Euclidean solution has a
spatially smooth pressure, with any chosen spatially constant normalization. -/
theorem smooth_pressure {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T) (c : ℂ) :
    ContDiff ℝ ∞ (fun y => fouriermanSynthesis volume id (modes volume (k n)
      (profile n (trace (m n) hT x t))) y - c) := by
  apply smooth volume id MeasurableEmbedding.id (fun _ _ => rfl) _ _
    _ (FluxNorm.raw_mem _ (by positivity) _)
  · apply CriticalVelocityIntegrability.euclidean _ _ (by positivity)
    exact CriticalInteriorPhysical.euclidean_slab n hT hν x hx t ht
  · unfold k FluxEnergy.wave
    fun_prop

theorem real_trace (u : H (m n)) :
    RealField volume id (profile n u) (modes volume (k n) (profile n u)) := by
  apply CriticalPhysicalReality.real_pair volume id (fun _ => rfl) (k n) _ _ (FluxNorm.raw_mem _ (by positivity) _)
  · exact CriticalPhysicalReality.hermitian_coefficients (m n) _ u
  · intro ξ
    exact CriticalPhysicalReality.wave_flip ξ.ofLp

theorem agrees {T : ℝ} (hT : 0<T) (x : Slab (m n) T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), modes volume (k n) (profile n (trace _ hT x t)) =
      CriticalPressure.Euclidean.pHat n (mid _ x t) := by
  have ha : SpatialFlux.alpha n = (n:ℝ)/2 + 1/2 := by unfold SpatialFlux.alpha; ring
  filter_upwards [middle_trace (M := m n) ((n:ℝ)/2) hT x] with t eq
  apply modes_congr
  change coefficients (m n) ((n:ℝ)/2) (trace _ hT x t) =ᵐ[volume] coefficients (m n) (SpatialFlux.alpha n) (mid _ x t)
  rw [ha]
  exact eq.symm


/-- The conservative momentum identity holds at every physical point and every
positive time for the complete, continuous representative of the Fourier rate. -/
theorem momentum {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T)
    (F : Lp (Velocity (n+2)) 1 (volume : Measure (FourierTrace.Euclidean (n+2))))
    (hF : ⇑F =ᵐ[volume] profile n (trace (m n) hT x t)) :
    PhysicalBalance volume id ν (profile n (trace (m n) hT x t)) (fouriermanMomentumRate volume (k n) ν F)
      (modes volume (k n) (profile n (trace (m n) hT x t))) := by
  let f := profile n (trace (m n) hT x t)
  have wk : (fun z : FourierTrace.Euclidean (n+2) => fouriermanWave (id z).ofLp) = k n := funext wave_eq
  have mom := CriticalVelocityIntegrability.euclidean (trace (m n) hT x t) ((n:ℝ)/2) (by positivity)
    (CriticalInteriorPhysical.euclidean_slab n hT hν x hx t ht)
  have sol : ∀ᵐ ξ ∂volume, ⟪fouriermanWave (id ξ).ofLp, f ξ⟫_ℂ = 0 := by
    filter_upwards [CriticalEuclidean.transverse (m n) ((n:ℝ)/2) (trace _ hT x t)] with ξ eq
    rw [wave_eq]
    exact eq
  have hs := physical_rate_slice (ν := ν) volume id measurable_id (fun _ _ => rfl) f
    (FluxNorm.raw_mem _ (by positivity) _) F hF mom sol
  rw [wk] at hs
  exact hs

end Euclidean

namespace Periodic
open SpatialFlux.Periodic
variable (n : ℕ)

abbrev profile := CriticalSpatialSynthesis.periodicCoefficients n

theorem profile_mem (u : H (m n false)) : MemLp (profile n u) 2 Measure.count := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
  apply integrable_full_lattice _ (by simp [profile,CriticalSpatialSynthesis.periodicCoefficients])
  have hi := FluxNorm.raw_mem (m n false) (r := (n:ℝ)/2) (by positivity) u
  apply (memLp_two_iff_integrable_sq_norm hi.1).mp hi |>.congr
  exact .of_forall fun j => by simp [profile,CriticalSpatialSynthesis.periodicCoefficients,j.2]

/-- The actual mean-zero periodic trace has smooth pressure on the real cover
at every positive time, with its zero-frequency pressure gauge. -/
theorem smooth_pressure {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T) (c : ℂ) :
    ContDiff ℝ ∞ (fun y => fouriermanSynthesis Measure.count latticeFrequency (modes Measure.count (k n)
      (profile n (trace (m n false) hT x t))) y - c) := by
  apply smooth Measure.count latticeFrequency CriticalSpatialSynthesis.lattice_embedding _
    _ (measurable_of_countable _) _ (profile_mem n _)
  · intro j
    apply integrable_full_lattice _ (by simp [profile,CriticalSpatialSynthesis.periodicCoefficients])
    have hi := periodic_sub false (trace _ hT x t) ((n:ℝ)/2) (by positivity)
      (CriticalInteriorPhysical.periodic_slab n false hT hν x hx t ht) j
    exact hi.congr (.of_forall fun z => by simp [profile,CriticalSpatialSynthesis.periodicCoefficients,z.2])
  · intro a b
    ext i
    exact Int.cast_sub _ _

theorem real_trace (u : H (m n false)) :
    RealField Measure.count latticeFrequency (profile n u) (modes Measure.count (k n) (profile n u)) := by
  apply CriticalPhysicalReality.real_pair Measure.count _ _ (k n) _ _ (profile_mem n u)
  · apply Measure.ae_count_iff.mpr
    intro z
    by_cases hz : z = 0
    · subst z; simp [profile,CriticalSpatialSynthesis.periodicCoefficients]
    · have h := Measure.ae_count_iff.mp (CriticalPhysicalReality.hermitian_coefficients (m n false) ((n:ℝ)/2) u) ⟨z,hz⟩
      simp only [profile,CriticalSpatialSynthesis.periodicCoefficients,dif_neg hz,dif_neg (neg_ne_zero.mpr hz)]
      exact h
  · intro z
    ext i
    simp [latticeFrequency]
  · intro z
    ext i
    change ((2*Real.pi*((-z i : ℤ):ℝ) : ℝ):ℂ) = -conj ((2*Real.pi*(z i : ℝ) : ℝ):ℂ)
    rw [Complex.conj_ofReal,Int.cast_neg,mul_neg,Complex.ofReal_neg]

theorem agrees {T : ℝ} (hT : 0<T) (x : Slab (m n false) T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), modes Measure.count (k n) (profile n (trace _ hT x t)) =
      CriticalPressure.Periodic.pHat n (mid _ x t) := by
  have ha : SpatialFlux.alpha n = (n:ℝ)/2 + 1/2 := by unfold SpatialFlux.alpha; ring
  filter_upwards [middle_trace (M := m n false) ((n:ℝ)/2) hT x] with t eq
  apply modes_congr _ _ (Measure.ae_count_iff.mpr _)
  intro z
  by_cases hz : z = 0
  · subst z; simp [profile,CriticalSpatialSynthesis.periodicCoefficients,raw_zero]
  · have h := Measure.ae_count_iff.mp eq ⟨z,hz⟩
    simpa only [profile,CriticalSpatialSynthesis.periodicCoefficients,raw,dif_neg hz,subraw,ha] using h.symm


theorem momentum {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) (t : ℝ) (ht : t ∈ Ioc 0 T)
    (F : Lp (Velocity (n+2)) 1 (Measure.count : Measure (SpatialFlux.Periodic.G n)))
    (hF : ⇑F =ᵐ[Measure.count] profile n (trace (m n false) hT x t)) :
    PhysicalBalance Measure.count latticeFrequency ν (profile n (trace (m n false) hT x t))
      (fouriermanMomentumRate Measure.count (k n) ν F) (modes Measure.count (k n) (profile n (trace _ hT x t))) := by
  let f := profile n (trace (m n false) hT x t)
  have wk : (fun z => fouriermanWave (latticeFrequency (d := n+2) z).ofLp) = k n := funext (fun z => wave_eq (latticeFrequency z))
  have sol : ∀ᵐ z ∂Measure.count, ⟪fouriermanWave (latticeFrequency z).ofLp, f z⟫_ℂ = 0 := by
    apply Measure.ae_count_iff.mpr
    intro z
    by_cases hz : z = 0
    · subst z; simp [f,profile,CriticalSpatialSynthesis.periodicCoefficients]
    · have h := Measure.ae_count_iff.mp (CriticalEuclidean.transverse (m n false) ((n:ℝ)/2) (trace _ hT x t)) ⟨z,hz⟩
      rw [wave_eq]
      dsimp only [f,profile,CriticalSpatialSynthesis.periodicCoefficients]
      rw [dif_neg hz]
      exact h
  have sub (a b : SpatialFlux.Periodic.G n) : latticeFrequency (a-b) = latticeFrequency a - latticeFrequency b := by
    ext i
    exact Int.cast_sub _ _
  have mom (j : ℕ) : Integrable (fun z => (1 + ‖latticeFrequency z‖)^j * ‖f z‖) Measure.count := by
    apply integrable_full_lattice _ (by simp [f,profile,CriticalSpatialSynthesis.periodicCoefficients])
    have hi := periodic_sub false (trace _ hT x t) ((n:ℝ)/2) (by positivity)
      (CriticalInteriorPhysical.periodic_slab n false hT hν x hx t ht) j
    exact hi.congr (.of_forall fun z => by simp [f,profile,CriticalSpatialSynthesis.periodicCoefficients,z.2])
  have hs := physical_rate_slice (ν := ν) Measure.count latticeFrequency (measurable_of_countable _) sub
    f (profile_mem n _) F hF mom sol
  rw [wk] at hs
  exact hs

end Periodic
#print axioms Euclidean.smooth_pressure
#print axioms Periodic.smooth_pressure
#print axioms Euclidean.real_trace
#print axioms Periodic.real_trace
#print axioms Euclidean.momentum
#print axioms Periodic.momentum
#print axioms Euclidean.agrees
#print axioms Periodic.agrees
end
end AttackOnStokes.Bridges.CriticalTracePressure
