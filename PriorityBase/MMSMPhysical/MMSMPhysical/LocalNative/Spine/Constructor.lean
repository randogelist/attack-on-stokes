import MMSMPhysical.LocalNative.Spine.Bessel
import MMSMPhysical.LocalNative.Spine.Convolution
import MMSMPhysical.LocalNative.Spine.Bounds

/-!
Native domain dispatch. The product operators are fixed once per
dimension. The linear estimates and both realizations are specialized
to the given viscosity. No law or exclusion premise enters this file.
-/

noncomputable section
open BTierLeanTreeMirror
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative
open CXCore

structure SlabFacts {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
    (i : MMSM.Case) (ν : MMSM.RealViscosity) (M : Chart d Ω)
    (lift : SpaceField i → M.X)
    (h : ∀ u, ENNReal.ofReal (‖lift u‖ ^ 2) ≤ charge i u) (N : Tensor M) where
  linear : LinearEstimates M ν
  spatial : SpatialEstimates i ν M lift
  comparison : Comparison (spatial.order linear N h)

def Cases (N : Products) : MMSM.Case → MMSM.RealViscosity → Type
  | (d, .torus), ν => SlabFacts (d, .torus) ν (lattice d.val)
      (@periodicLift d.val) (@periodic_bound d.val) (N.periodic d.val d.property)
  | (d, .wholeSpace), ν => SlabFacts (d, .wholeSpace) ν (angular d.val)
      (@angularLift d.val) (@angular_bound d.val) (N.euclidean d.val d.property)

/-- The remaining deterministic estimates are parameters of the constructor.
No record field takes LocalAnalysis, Heat, PhysicalReadout, Coordinates,
a collection of existing flows, or existence of a physical solution. -/
structure Inputs where
  productBounds : ProductBounds
  estimates : ∀ i ν, Cases productBounds.products i ν
  whole : WholeCalculus

theorem readCases (N : Products) (E : ∀ i ν, Cases N i ν)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    PhysicalReadout (N.heat i ν) := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus =>
    let B : SlabFacts (d, .torus) ν (lattice d.val)
      (@periodicLift d.val) (@periodic_bound d.val) (N.periodic d.val d.property) :=
        E (d, .torus) ν
    exact B.comparison.read (N.heat_zero (d, .torus) ν)
  | wholeSpace =>
    let B : SlabFacts (d, .wholeSpace) ν (angular d.val)
      (@angularLift d.val) (@angular_bound d.val) (N.euclidean d.val d.property) :=
        E (d, .wholeSpace) ν
    exact B.comparison.read (N.heat_zero (d, .wholeSpace) ν)

namespace Inputs
variable (F : Inputs)

def graph : ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity, GraphInputs i ν
  | (d, .torus), ν =>
      let B : SlabFacts (d, .torus) ν (lattice d.val)
        (@periodicLift d.val) (@periodic_bound d.val) (F.productBounds.products.periodic d.val d.property) :=
          F.estimates (d, .torus) ν
      B.spatial.graph B.linear
  | (d, .wholeSpace), ν =>
      let B : SlabFacts (d, .wholeSpace) ν (angular d.val)
        (@angularLift d.val) (@angular_bound d.val) (F.productBounds.products.euclidean d.val d.property) :=
          F.estimates (d, .wholeSpace) ν
      B.spatial.graph B.linear

theorem read (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    PhysicalReadout (F.productBounds.products.heat i ν) := readCases F.productBounds.products F.estimates i ν

/-- All five fields of the exact r5 record. -/
def localAnalysis : CXCore.LocalAnalysis where
  heat := F.productBounds.products.heat
  read := F.read
  normalize := LocalNative.normalize F.whole
  coordinates i ν := (F.graph i ν).coordinates
  bound := LocalNative.bound F.whole

end Inputs
end MMSMPhysical.LocalNative
end
