import Spine.Bridges.DomainResponse
import Spine.Bridges.PeriodicInterpolation
import Spine.Bridges.PeriodicFlux
import Spine.Bridges.SpatialTensor

namespace AttackOnStokes.Bridges.CriticalDuhamel
open MeasureTheory FourierTrace StokesSpectrum GraphData RetardedResponse NormalizedResponse
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

namespace Euclidean
variable (d : ℕ)
abbrev model := FourierTrace.euclidean (d+2)
def constant (T ν : ℝ) := (1+ν*T)^(3/4:ℝ)*ν^(-(1/4:ℝ))

/-- The actual symmetrized projected divergence and pre-divergence tensor
are both bounded by the chosen common spatial product constant. -/
def convection := NormalizedResponse.symmetrize (SpatialFlux.Euclidean.B d)
def productConstant := max (TensorReadout.tensorNorm (SpatialTensor.Euclidean.B d)) (spatialNorm (convection d))

private theorem tensor_bound : TensorReadout.tensorNorm (SpatialTensor.Euclidean.B d) ≤ productConstant d := le_max_left _ _
private theorem convection_bound : spatialNorm (convection d) ≤ productConstant d := le_max_right _ _

variable {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
include hT hν in
private theorem nonnegative : 0 ≤ constant T ν := by unfold constant; positivity

theorem embedding : GraphData.Bounded (model d) true hT hν (constant T ν) := GraphInterpolation.inhomogeneous (model d) hT hν

def domain : M4_2R.Context (H (model d)) (Data (model d) T) :=
  DomainResponse.euclideanContext (model d) (embedding d hT hν) (nonnegative hT hν)
    (SpatialTensor.Euclidean.B d) (convection d) (convection_bound d)

/-- The registered signed causal Duhamel response on the physical Euclidean inhomogeneous graph in every dimension d+2. -/
theorem native_conclusion : M4_2R.conclusion (domain d hT hν) := by
  apply DomainResponse.euclidean (model d) (embedding d hT hν) (nonnegative hT hν)
    (SpatialTensor.Euclidean.B d) (convection d) (convection_bound d) (tensor_bound d)
  rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (safe : Data (model d) T ≃L[ℝ] Y)

/-- The graph and forcing use the same raw velocity, weak derivative, viscous
generator and nonlinear projected tensor as the domain response. -/
def aggregateContext : M4_2.Context (H (model d)) (F (model d) T) (Data (model d) T) :=
  let M := model d
  let c := constant T ν
  let Q := embedding d hT hν
  let hc := nonnegative hT hν
  let B := convection d
  M4_2.responseContext (ResponseCoordinates.coordinates M hν) (force M Q hc B)
    (ResponseCoordinates.timeDerivative M true hT hν) (ResponseCoordinates.diffusion M true hT hν)
    (inv M Q hc B (convection_bound d)) (gain (NormalizedResponse.kappa ν (productConstant d) c)) safe

theorem aggregate : M4_2.conclusion (aggregateContext d hT hν safe) :=
  DomainResponse.aggregate (model d) (embedding d hT hν) (nonnegative hT hν)
    (convection d) (convection_bound d) safe (NormalizedResponse.symm (SpatialFlux.Euclidean.B d))

#print axioms native_conclusion
#print axioms aggregate
end Euclidean

namespace Periodic
variable (d : ℕ) (h : Bool)
abbrev model := FourierTrace.periodic (d+2) h
def constant (h : Bool) (ν : ℝ) := Real.sqrt (PeriodicGraph.gapFactor h) * ν^(-(1/4:ℝ))

/-- The actual symmetrized projected divergence and pre-divergence tensor
are both bounded by the chosen common spatial product constant. -/
def convection := NormalizedResponse.symmetrize (SpatialFlux.Periodic.B d h)
def productConstant := max (TensorReadout.tensorNorm (SpatialTensor.Periodic.B d h)) (spatialNorm (convection d h))

private theorem tensor_bound : TensorReadout.tensorNorm (SpatialTensor.Periodic.B d h) ≤ productConstant d h := le_max_left _ _
private theorem convection_bound : spatialNorm (convection d h) ≤ productConstant d h := le_max_right _ _

variable {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
include hν in
private theorem nonnegative : 0 ≤ constant h ν := by unfold constant; positivity

theorem embedding : GraphData.Bounded (model d h) (!h) hT hν (constant h ν) := PeriodicInterpolation.periodic_embedding h hT hν

def domain : M4_2T.Context (H (model d h)) (Data (model d h) T) :=
  DomainResponse.periodicContext (model d h) (embedding d h hT hν) (nonnegative h hν)
    (SpatialTensor.Periodic.B d h) (convection d h) (convection_bound d h) h

/-- The registered signed causal Duhamel response on the physical mean-zero torus in either metric in every dimension d+2. -/
theorem native_conclusion : M4_2T.conclusion (domain d h hT hν) := by
  apply DomainResponse.periodic (model d h) (embedding d h hT hν) (nonnegative h hν)
    (SpatialTensor.Periodic.B d h) (convection d h) (convection_bound d h) h (tensor_bound d h)
  cases h <;> simp [constant,PeriodicGraph.gapFactor]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (safe : Data (model d h) T ≃L[ℝ] Y)

/-- The graph and forcing use the same raw velocity, weak derivative, viscous
generator and nonlinear projected tensor as the domain response. -/
def aggregateContext : M4_2.Context (H (model d h)) (F (model d h) T) (Data (model d h) T) :=
  let M := model d h
  let c := constant h ν
  let Q := embedding d h hT hν
  let hc := nonnegative h hν
  let B := convection d h
  M4_2.responseContext (ResponseCoordinates.coordinates M hν) (force M Q hc B)
    (ResponseCoordinates.timeDerivative M (!h) hT hν) (ResponseCoordinates.diffusion M (!h) hT hν)
    (inv M Q hc B (convection_bound d h)) (gain (NormalizedResponse.kappa ν (productConstant d h) c)) safe

theorem aggregate : M4_2.conclusion (aggregateContext d h hT hν safe) :=
  DomainResponse.aggregate (model d h) (embedding d h hT hν) (nonnegative h hν)
    (convection d h) (convection_bound d h) safe (NormalizedResponse.symm (SpatialFlux.Periodic.B d h))

#print axioms native_conclusion
#print axioms aggregate
end Periodic
end
end AttackOnStokes.Bridges.CriticalDuhamel
