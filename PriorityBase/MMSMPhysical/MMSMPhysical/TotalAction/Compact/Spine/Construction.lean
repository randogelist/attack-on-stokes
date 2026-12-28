import MMSMPhysical.TotalAction.Compact.Spine.Charts

/-! BX45–48. Physical hypotheses for a single construction of both the
compact windows and the higher-dimensional spatial witnesses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ContDiff

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open Native CXCore
namespace Fixed
section TorusData
open Periodic Cell

structure PeriodicTests (i : MMSM.Case) (b : Transport (i.1,.torus)) where
  tests : Tests b (@torusLift i.1.val) (@CellSlice i.1.val)
    (@Cell.lap i.1.val) (@Cell.adv i.1.val) (@Cell.grad i.1.val)
  vel : ∀ (v : Physical.Velocity i.1.val) U, Cell.Smooth v U → ∀ t ∈ Ico (0 : ℝ) U,
    (∀ x, divergence (v t) x = 0) → (∫ x, v t x) = 0 → tests.vel (v t)
  pres : ∀ (p : Periodic.Pressure i.1.val) (U : ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × Space i.1.val => p z.1 (quotientPoint z.2))
      (Ico 0 U ×ˢ (univ : Set (Space i.1.val))) → ∀ t ∈ Ico (0 : ℝ) U, tests.pres (p t)
  localJet : ∀ (v : Physical.Velocity i.1.val) U, Cell.Smooth v U →
    ∀ T < U, 0 < T → ∀ φ ∈ b.test, (tests.probe φ).Regular v (Cell.dt v) T
  jetCont : ∀ (v : Physical.Velocity i.1.val) U, Cell.Smooth v U →
    ∀ m : ℕ, ContinuousOn (fun t => Cell.energy m (v t)) (Ico 0 U)

def PeriodicTests.localData {i : MMSM.Case} {b : Transport (i.1,.torus)}
    (p : PeriodicTests i b) : Cell.LocalData i.1.val b.ops.model where
  chart := p.tests.chart
  vel := p.vel
  pres := p.pres
  localJet := p.localJet
  jetCont := p.jetCont
  parseval := fun f hf m => (p.tests.raw f hf).parseval m

end TorusData

section WholeData
open ModifiedNSE.Euclidean

structure WholeTests (i : MMSM.Case) (b : Transport (i.1,.wholeSpace)) where
  tests : Tests b (@wholeLift i.1.val) (@WholeOK i.1.val)
    (@laplacian i.1.val) (@Euclid.adv i.1.val) (@gradient i.1.val)
  vel : ∀ (v : Velocity i.1.val) τ, Euclid.Smooth v τ → ∀ t, Active τ t →
    (∀ x, divergence (v t) x = 0) → FiniteSlice (v t) →
    (∀ m : ℕ, fieldMoment m (v t) < ⊤) → tests.vel (v t)
  pres : ∀ (p : Pressure i.1.val) (τ : ℝ≥0∞),
    ContDiffOn ℝ ∞ (fun z : ℝ × Space i.1.val => p z.1 z.2) {z | Active τ z.1} →
    ∀ t, Active τ t → tests.pres (p t)
  localJet : ∀ (v : Velocity i.1.val) τ, Euclid.Smooth v τ →
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      ∀ φ ∈ b.test, (tests.probe φ).Regular v (Euclid.dt v) T

def WholeTests.localData {i : MMSM.Case} {b : Transport (i.1,.wholeSpace)}
    (p : WholeTests i b) : Euclid.LocalData i.1.val b.ops.model where
  chart := p.tests.chart
  vel := p.vel
  pres := p.pres
  localJet := p.localJet
  parseval := fun f hf => wholeLift_parseval f (p.tests.raw f hf)

end WholeData

/-- Neither a compact-window witness nor a packet inequality occurs
in this input. Both branches use the prescribed physical lift. -/
structure Construction where
  transport : ∀ i, Transport i
  torus : ∀ i : MMSM.Case, PeriodicTests i (transport (i.1,.torus))
  whole : ∀ i : MMSM.Case, WholeTests i (transport (i.1,.wholeSpace))

variable (c : Construction)

def Construction.analysis : Analysis where
  ops := fun i => (c.transport i).ops
  torus := fun i => (c.torus i).localData
  whole := fun i => (c.whole i).localData
  torusCoeff := fun i f hf => torusLift_coeff f ((c.torus i).tests.raw f hf).ok
  wholeCoeff := fun i f hf h => wholeLift_coeff f ((c.whole i).tests.raw f hf) h

def Construction.high : c.analysis.atlas.High :=
  c.analysis.high (fun i _ => (c.transport i).law)

/-- The two functions in (100)–(101) are fixed even before choosing
the transport and test data. Values outside the active interval are zero. -/
def nativeLift : ∀ i : MMSM.Case, SpaceField i → H i
  | (d,.torus) => @torusLift d.val
  | (d,.wholeSpace) => @wholeLift d.val

variable (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)

def pathVelocity : ℝ → H i :=
  activePart (duration i ν a) (fun t => nativeLift i ((pw.nativeFlows i ν).velocity a t))

def dissipation (t : ℝ) : ℝ := (spec i).moment 2 (pathVelocity i ν a t)

theorem Construction.velocity_eq :
    c.analysis.atlas.velocity i ν a = pathVelocity i ν a := by
  rcases i with ⟨d,r⟩
  cases r <;> rfl

theorem Construction.dissipation_eq :
    c.analysis.atlas.dissipation i ν a = dissipation i ν a := by
  change (fun t => (spec i).moment 2 (c.analysis.atlas.velocity i ν a t)) = _
  rw [c.velocity_eq] <;> rfl

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
