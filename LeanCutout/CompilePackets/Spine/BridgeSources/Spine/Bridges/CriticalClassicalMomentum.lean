import Spine.Bridges.CriticalCanonicalEvolution
import Spine.Bridges.CriticalTracePressure

namespace AttackOnStokes.Bridges.CriticalClassicalMomentum
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalLifetime CriticalMetric
open CriticalVelocityIntegrability Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace ComplexConjugate FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 850000

variable {d : ℕ}

/-- Pointwise unforced incompressible Navier–Stokes on physical space at time t.
The time derivative is the ordinary derivative of this same physical velocity.
Both Fourier syntheses are real, and the pressure permits every real gauge. -/
def EquationAt (ν : ℝ) (u : ℝ → (EuclideanSpace ℝ (Fin d)) → Velocity d) (p : (EuclideanSpace ℝ (Fin d)) → ℂ) (t : ℝ) : Prop :=
  ∀ x : (EuclideanSpace ℝ (Fin d)), fouriermanConj d (u t x) = u t x ∧ conj (p x) = p x ∧
    DifferentiableAt ℝ (fun z => u z x) t ∧ (∑ j, fouriermanPartial j (u t) x j) = 0 ∧
    ∀ (c : ℝ) (i : Fin d), (deriv (fun z => u z x) t) i +
      (∑ j, u t x j • fouriermanPartial j (u t) x) i + fouriermanPartial i (fun y => p y - (c:ℂ)) x =
        ν • (∑ j, fouriermanPartial j (fouriermanPartial j (u t)) x) i

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] [MeasurableAdd₂ G] [MeasurableNeg G]
    (freq : G → (EuclideanSpace ℝ (Fin d))) (hm : Measurable freq) (wave : G → Velocity d)

omit [SFinite μ] [μ.IsAddRightInvariant] [MeasurableAdd₂ G] [MeasurableNeg G] in
include hm in
private theorem fromEvolution {ν δ T t : ℝ} (ht : t ∈ Ioo δ T) (f : ℝ → G → Velocity d) (p : G → ℂ)
    (evol : CriticalCanonicalEvolution.Evolution μ wave ν δ T f)
    (real : CriticalPhysicalReality.RealField μ freq (f t) p)
    (balance : ∀ F : Lp (Velocity d) 1 μ, ⇑F =ᵐ[μ] f t →
      CriticalPhysical.PhysicalBalance μ freq ν (f t) (fouriermanMomentumRate μ wave ν F) p) :
    EquationAt ν (fun z => fouriermanSynthesis μ freq (f z)) (fouriermanSynthesis μ freq p) t := by
  obtain ⟨F,R,_,_,hf,hr,_,der⟩ := evol
  have hc := Ioo_subset_Icc_self ht
  have eq := balance (F t) (hf t hc)
  intro x
  have hx := (CriticalCanonicalEvolution.synthesis μ freq hm hc x hf (der t hc)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have rate : fouriermanSynthesis μ freq (R t) x = fouriermanSynthesis μ freq (fouriermanMomentumRate μ wave ν (F t)) x := by
    apply integral_congr_ae
    filter_upwards [hr t hc] with ξ h
    rw [h]
  refine ⟨(real x).1,(real x).2,hx.differentiableAt,(eq 0 x).1,?_⟩
  intro c i
  rw [hx.deriv,rate]
  exact (eq (c:ℂ) x).2 i

private theorem standardWave (z : (EuclideanSpace ℝ (Fin d))) : fouriermanWave z.ofLp = FluxEnergy.wave z := by
  ext i; simp [fouriermanWave,FluxEnergy.wave,Complex.real_smul]

private theorem euclideanBalance (n : ℕ) {ν t T : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν) (ht : 0 < t) (htT : t < T)
    (F : Lp (Velocity (n+2)) 1 (volume : Measure (FourierTrace.Euclidean (n+2))))
    (hF : ⇑F =ᵐ[volume] CriticalTracePressure.Euclidean.profile n (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) :
    let f := CriticalTracePressure.Euclidean.profile n (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)
    CriticalPhysical.PhysicalBalance volume id ν f (fouriermanMomentumRate volume (SpatialFlux.Euclidean.k n) ν F)
      (CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) f) := by
  intro f
  obtain ⟨p,hT,_,sol,agree,_,_⟩ := (CriticalGlobal.euclidean n hν a small).1 T (ht.trans htT)
  have e : CriticalTracePressure.Euclidean.profile n (trace _ hT p t) = f :=
    congrArg (CriticalTracePressure.Euclidean.profile n) (agree ⟨ht.le,htT.le⟩)
  let P := fun g => CriticalPhysical.PhysicalBalance volume id ν g (fouriermanMomentumRate volume (SpatialFlux.Euclidean.k n) ν F)
    (CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) g)
  exact (congrArg P e).mp (CriticalTracePressure.Euclidean.momentum n hT hν p sol t ⟨ht,htT.le⟩ F (e.symm ▸ hF))

/-- At every positive time and every Euclidean spatial point the canonical rough
small-data velocity and its actual Fourier pressure obey the ordinary momentum
and divergence equations. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    (t : ℝ) (ht : 0 < t) :
    let f := fun z => CriticalTracePressure.Euclidean.profile n
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a z)
    EquationAt ν (fun z => fouriermanSynthesis volume id (f z))
      (fouriermanSynthesis volume id (CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) (f t))) t := by
  intro f
  obtain ⟨δ,hd,hdt⟩ := exists_between ht
  let T := t+1
  have htT : t < T := by dsimp [T]; linarith
  have evol := CriticalCanonicalEvolution.euclidean n hν a small hd (hdt.trans htT)
  have kw : (fun z : FourierTrace.Euclidean (n+2) => fouriermanWave z.ofLp) = SpatialFlux.Euclidean.k n := funext standardWave
  rw [kw] at evol
  apply fromEvolution volume id measurable_id (SpatialFlux.Euclidean.k n) ⟨hdt,htT⟩ f _ evol
    (CriticalTracePressure.Euclidean.real_trace n _)
  exact fun F hF => euclideanBalance n hν a small ht htT F hF

private theorem periodicBalance (n : ℕ) {ν t T : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν) (ht : 0 < t) (htT : t < T)
    (F : Lp (Velocity (n+2)) 1 (Measure.count : Measure (Fin (n+2) → ℤ)))
    (hF : ⇑F =ᵐ[Measure.count] CriticalTracePressure.Periodic.profile n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) :
    let f := CriticalTracePressure.Periodic.profile n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)
    CriticalPhysical.PhysicalBalance Measure.count latticeFrequency ν f (fouriermanMomentumRate Measure.count (SpatialFlux.Periodic.k n) ν F)
      (CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) f) := by
  intro f
  obtain ⟨p,hT,_,sol,agree,_,_⟩ := (CriticalGlobal.periodic n hν a small).1 T (ht.trans htT)
  have e : CriticalTracePressure.Periodic.profile n (trace _ hT p t) = f :=
    congrArg (CriticalTracePressure.Periodic.profile n) (agree ⟨ht.le,htT.le⟩)
  let P := fun g => CriticalPhysical.PhysicalBalance Measure.count latticeFrequency ν g (fouriermanMomentumRate Measure.count (SpatialFlux.Periodic.k n) ν F)
    (CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) g)
  exact (congrArg P e).mp (CriticalTracePressure.Periodic.momentum n hT hν p sol t ⟨ht,htT.le⟩ F (e.symm ▸ hF))

/-- On the real cover of the unit torus the canonical mean-zero periodic velocity
satisfies the identical physical system at every positive time and spatial point. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    (t : ℝ) (ht : 0 < t) :
    let f := fun z => CriticalTracePressure.Periodic.profile n
      (velocity _ true (SpatialFlux.Periodic.B n false) hν a z)
    EquationAt ν (fun z => fouriermanSynthesis Measure.count latticeFrequency (f z))
      (fouriermanSynthesis Measure.count latticeFrequency (CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) (f t))) t := by
  intro f
  obtain ⟨δ,hd,hdt⟩ := exists_between ht
  let T := t+1
  have htT : t < T := by dsimp [T]; linarith
  have evol := CriticalCanonicalEvolution.periodic n hν a small hd (hdt.trans htT)
  have kw : (fun z : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency z).ofLp) = SpatialFlux.Periodic.k n :=
    funext fun z => standardWave (latticeFrequency z)
  rw [kw] at evol
  apply fromEvolution Measure.count latticeFrequency (measurable_of_countable _) (SpatialFlux.Periodic.k n) ⟨hdt,htT⟩ f _ evol
    (CriticalTracePressure.Periodic.real_trace n _)
  exact fun F hF => periodicBalance n hν a small ht htT F hF

/-- Inverse lattice synthesis is invariant under every integer translation of
the physical coordinate. This applies to both the velocity and pressure profiles. -/
theorem lattice_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : (Fin d → ℤ) → E) (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    fouriermanSynthesis Measure.count latticeFrequency f (x + latticeFrequency z) =
      fouriermanSynthesis Measure.count latticeFrequency f x := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  have int : ⟪latticeFrequency k,latticeFrequency z⟫_ℝ = ((∑ i, z i * k i : ℤ) : ℝ) := by
    simp [PiLp.inner_apply,latticeFrequency]
  have char : Real.fourierChar ⟪latticeFrequency k,latticeFrequency z⟫_ℝ = 1 := by
    rw [int,Real.fourierChar_apply',Circle.exp_two_pi_mul_int]
  apply congrArg (fun c : Circle => c • f k)
  exact (congrArg Real.fourierChar (inner_add_right (latticeFrequency k) x (latticeFrequency z))).trans
    ((Real.fourierChar.map_add_eq_mul _ _).trans (by rw [char,mul_one]))

#print axioms lattice_periodic

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalClassicalMomentum
