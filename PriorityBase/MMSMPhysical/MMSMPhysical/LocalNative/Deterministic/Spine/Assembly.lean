import MMSMPhysical.LocalNative.Deterministic.Spine.Comparison
import MMSMPhysical.LocalNative.Deterministic.Spine.WholeEquations
import MMSMPhysical.LocalNative.Deterministic.Spine.Phase
import MMSMPhysical.LocalNative.Deterministic.Spine.Seed

/-! Explicit remaining implementation obligations. These are parameters
of the candidate, independent of the probabilistic premise. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}

abbrev TP (d : ℕ) (hd : 2 ≤ d) := lattice_productFacts d hd
abbrev WP (d : ℕ) (hd : 2 ≤ d) := angular_productFacts d hd

/-- Sobolev mapping properties of the force and its finite-band differential equation. -/
def TimeTests (P : ProductFacts M) (ν : MMSM.RealViscosity) : Prop :=
  ∀ s δ : ℝ, 0 ≤ s → 0 < δ → ∀ b ∈ M.smoothCore, ∀ y : Paths M,
    y = heatPath M ν δ (M.half b) + graphQ P ν δ y y →
    ∀ z : ℝ → M.X, (∀ t, M.half (z t) = y (clock s δ t)) →
    (∀ t ∈ Icc s (s+δ), z t ∈ M.smoothCore) →
    (∀ m, ContinuousOn (fun t => M.higher m (z t)) (Icc s (s+δ))) →
    TimeFacts P ν s (s+δ) z

def buildPaths (P : ProductFacts M) (ν : MMSM.RealViscosity) (hd : 2 ≤ d)
    (wave : Translation.AdditiveWave M)
    (time : TimeTests P ν) : PathFacts P ν where
  phaseData := Translation.facts P wave hd (smoothSeed P) ν
  laplace δ hδ := laplace_rule _
  evolution := time

structure TorusInputs (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) where
  equations : TorusEquations hd (TP d hd) ν
  time : TimeTests (TP d hd) ν
  output : TorusTests (TP d hd) ν

structure WholeInputs (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) where
  equations : WholeEquations hd (WP d hd) ν
  time : TimeTests (WP d hd) ν
  output : WholeTests (WP d hd) ν

structure PhysicalTests where
  initial : ∀ d : ℕ, ∀ hd : 2 ≤ d, InitialFacts (wholeModel d hd)
  periodic : ∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ ν, TorusInputs d hd ν
  whole : ∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ ν, WholeInputs d hd ν

def estimates (R : PhysicalTests) (W : WholeFacts) : ∀ i ν, Cases native_productBounds.products i ν
  | (d,.torus), ν =>
      let h := R.periodic d.val d.property ν
      slabFacts d.property (torusCoreLaw d.property) (torusInitialNative d.property)
        (torusSlices d.property _ ν h.equations)
        (buildPaths _ ν d.property (Translation.periodic_wave _) h.time)
        (torusOutput d.property h.output)
        (native_productBounds.products.periodic d.val d.property)
  | (d,.wholeSpace), ν =>
      let h := R.whole d.val d.property ν
      let f := h.equations.transform
      slabFacts d.property (whole_core d.property f) (R.initial d.val d.property)
        (wholeSlices d.property _ ν W h.equations)
        (buildPaths _ ν d.property (Translation.whole_wave _) h.time)
        (wholeOutput d.property f h.output)
        (native_productBounds.products.euclidean d.val d.property)

def inputs (R : PhysicalTests) (W : WholeFacts) : Inputs where
  productBounds := native_productBounds
  estimates := estimates R W
  whole := wholeCalculus W

end MMSMPhysical.LocalNative.Deterministic
end
