import Spine.Bridges.CriticalInteriorOrders
import Spine.Bridges.CriticalTraceReadout
import Spine.Bridges.CriticalGlobal

namespace AttackOnStokes.Bridges.CriticalInteriorPhysical

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric
open CriticalSmoothingTrace CriticalLifetime CriticalInteriorOrders
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1100000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Every positive time of every finite solution slab has all physical
Fourier moments, including the right endpoint of that slab. -/
def SlabMoments (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M) : Prop :=
  ∀ {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : Slab M T), solves M b (-B) hT hν p →
    ∀ t ∈ Ioc 0 T, ∀ j, moment W j (trace M hT p t)

private theorem of_gains (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M)
    (gain : CriticalGraphOrbit.Gains M b B W) (readout : CriticalTraceMoments.TraceGain M b B W) :
    SlabMoments M b B W := by
  intro T ν hT hν p sol t ht
  apply positive_orders W b (-B) hν hT _ _ p sol t ht
  · intro S hS y hy j hm
    exact gain S ν hS hν y hy j hm
  · intro S hS y hy j hm
    exact readout hS hν y hy j hm

/-- All positive times on the Euclidean physical graph in every dimension d ≥ 2. -/
theorem euclidean_slab (n : ℕ) :
    SlabMoments (FourierTrace.euclidean (n+2)) true (SpatialFlux.Euclidean.B n) (physical _ true) :=
  of_gains _ _ _ _ (CriticalGraphOrbit.euclidean n) (CriticalTraceMoments.euclidean n)

/-- Both native Sobolev charts on the mean-zero periodic lattice. -/
theorem periodic_slab (n : ℕ) (hom : Bool) :
    SlabMoments (FourierTrace.periodic (n+2) hom) (!hom) (SpatialFlux.Periodic.B n hom) (physical _ (!hom)) :=
  of_gains _ _ _ _ (CriticalGraphOrbit.periodic n hom) (CriticalTraceMoments.periodic n hom)

/-- The canonical Euclidean velocity with the registered quartic action
bound has all spatial Fourier moments at every positive time. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν) :
    CriticalGlobal.Conclusion _ true (SpatialFlux.Euclidean.B n) n hν a (CriticalDomainBudget.euclideanD n) ∧
    ∀ t, 0 < t → ∀ j, moment (physical _ true) j (velocity _ true (SpatialFlux.Euclidean.B n) hν a t) := by
  have global := CriticalGlobal.euclidean n hν a small
  refine ⟨global, ?_⟩
  intro t ht j
  obtain ⟨x,hT,_,hx,agree,_,_⟩ := global.1 t ht
  exact (congrArg (moment (physical _ true) j) (agree ⟨ht.le,le_rfl⟩)).mp
    (euclidean_slab n hT hν x hx t ⟨ht,le_rfl⟩ j)

/-- The same positive-time moments and action bound hold for the canonical
mean-zero periodic velocity without any further smallness assumptions. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν) :
    CriticalGlobal.Conclusion _ true (SpatialFlux.Periodic.B n false) n hν a (CriticalDomainBudget.periodicD n) ∧
    ∀ t, 0 < t → ∀ j, moment (physical _ true) j (velocity _ true (SpatialFlux.Periodic.B n false) hν a t) := by
  have global := CriticalGlobal.periodic n hν a small
  refine ⟨global, ?_⟩
  intro t ht j
  obtain ⟨x,hT,_,hx,agree,_,_⟩ := global.1 t ht
  exact (congrArg (moment (physical _ true) j) (agree ⟨ht.le,le_rfl⟩)).mp
    (periodic_slab n false hT hν x hx t ⟨ht,le_rfl⟩ j)

#print axioms euclidean_slab
#print axioms periodic_slab
#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalInteriorPhysical
