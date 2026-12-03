import Spine.Bridges.CriticalTraceMoments
import Spine.Bridges.CriticalGraphOrbit

namespace AttackOnStokes.Bridges.CriticalTraceMoments
open MeasureTheory Set FourierTrace StokesSpectrum GraphData CriticalMetric CriticalSmoothingTrace
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) {b : Bool} {T ν c : ℝ}

/-- The trace counterpart of the nonlinear high-mode gain. A single finite initial
restart-mode moment supplies the next physical trace moment everywhere on that slab. -/
theorem solved (hT : 0 < T) (hν : 0 < ν) (emb : Bounded M b hT hν c) (hc : 0 ≤ c)
    (B : H M →L[ℝ] H M →L[ℝ] H M) {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (adv : ∀ i h u v, CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h (B u v) =
      B (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h u)
        (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h v))
    (p : CriticalEndpoint.Slab M T) (sol : CriticalEndpoint.solves M b (-B) hT hν p)
    (j : ℕ) (hm : MemLp (fun ξ => W.ρ ξ ^ j • modes p.1.1 ξ) 2 M.μ) :
    ∀ t ∈ Icc 0 T, moment W (j+1) (StokesEvaluation.trace (scale M) hT p t) := by
  obtain ⟨x,hx,smooth⟩ := CriticalGraphOrbit.regularity M hT hν emb hc B D adv p sol
  exact hx ▸ nativeRadial M b hT hν D radius x (j+1)
    (fun i => smooth i (j+1) (dataOrder (D i) p.1.1 j hm).contDiffAt)

/-- A solved-slab restart datum supplies the next physical radial moment at all times. -/
def TraceGain (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) (W : Radius M) : Prop :=
  ∀ {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (p : CriticalEndpoint.Slab M T),
    CriticalEndpoint.solves M b (-B) hT hν p → ∀ j : ℕ,
    MemLp (fun ξ => W.ρ ξ ^ j • modes p.1.1 ξ) 2 M.μ →
      ∀ t ∈ Icc 0 T, moment W (j+1) (StokesEvaluation.trace (scale M) hT p t)

/-- On Euclidean space, the initial restart moment acts on all physical times. -/
theorem euclidean (n : ℕ) : TraceGain (FourierTrace.euclidean (n+2)) true
    (SpatialFlux.Euclidean.B n) (physical _ true) := by
  intro T ν hT hν p sol j hm
  apply solved _ hT hν (CriticalDuhamel.Euclidean.embedding n hT hν)
    (by unfold CriticalDuhamel.Euclidean.constant; positivity) (SpatialFlux.Euclidean.B n)
    euclideanDirection CriticalHighMoments.euclidean_radius _ p sol j hm
  exact fun i h u v => CriticalFluxPhase.euclidean n i h u v

/-- On the mean-zero lattice, the physical readout uses the same solution and both
native choices of Sobolev chart. -/
theorem periodic (n : ℕ) (hom : Bool) : TraceGain (FourierTrace.periodic (n+2) hom) (!hom)
    (SpatialFlux.Periodic.B n hom) (physical _ (!hom)) := by
  intro T ν hT hν p sol j hm
  apply solved _ hT hν (CriticalDuhamel.Periodic.embedding n hom hT hν)
    (by unfold CriticalDuhamel.Periodic.constant; positivity) (SpatialFlux.Periodic.B n hom)
    (periodicDirection hom) (CriticalHighMoments.periodic_radius hom) _ p sol j hm
  exact fun i h u v => CriticalFluxPhase.periodic n hom i h u v

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalTraceMoments
