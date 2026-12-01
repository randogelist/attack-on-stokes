import Mathlib

/-!
Mathbook QFB: standalone endpoint and conditional Spine candidate.
Source: randogelist/Methlib @ f70d495e952c952ccc87a390194dd1621643a233.
The selected original declaration texts are retained verbatim in their
original namespaces. The import boundary is now Mathlib only.
No original QFB theorem or project module is imported.
The final composition has explicit hypotheses, not a proof of QFB.
Static source extraction only; no Netcup compilation or axiom audit yet.
-/
set_option autoImplicit false
set_option Elab.async true

open Set Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal Topology Interval

namespace SingularClosure
noncomputable section

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Contracts.lean
   Git blob: 7d64a61a47bedb2bd7a2801641c5959178837f04 -/

abbrev Vec := EuclideanSpace ℝ (Fin 3)

abbrev Field := Vec → Vec

abbrev Velocity := ℝ → Field

abbrev Pressure := ℝ → Vec → ℝ

def unitVector (i : Fin 3) : Vec :=
  EuclideanSpace.single i (1 : ℝ)

def unitCube : Set Vec :=
  {x | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}

def SpatialPeriodic {E : Type*} (f : Vec → E) : Prop :=
  ∀ (x : Vec) (i : Fin 3), f (x + unitVector i) = f x

def spatialMean (a : Field) : Vec :=
  ∫ x in unitCube, a x

def MeanZero (a : Field) : Prop :=
  IntegrableOn a unitCube volume ∧ spatialMean a = 0

def PressureMeanZero (p : Vec → ℝ) : Prop :=
  IntegrableOn p unitCube volume ∧ (∫ x in unitCube, p x) = 0

def coordinateDerivative (a : Field) (i : Fin 3) (x : Vec) : Vec :=
  fderiv ℝ a x (unitVector i)

def divergence (a : Field) (x : Vec) : ℝ :=
  ∑ i : Fin 3, coordinateDerivative a i x i

def gradient (p : Vec → ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ p x (unitVector i))

def laplacian (a : Field) (x : Vec) : Vec :=
  ∑ i : Fin 3, fderiv ℝ (coordinateDerivative a i) x (unitVector i)

def convection (a : Field) (x : Vec) : Vec :=
  fderiv ℝ a x (a x)

def timeDerivative (u : Velocity) (t : ℝ) (x : Vec) : Vec :=
  derivWithin (fun s : ℝ => u s x) (Ici (0 : ℝ)) t

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FiniteParseval.lean
   Git blob: d519f88b4af3e354c0af670e19db69bc3ec3724f -/

def physicalEnergy (v : Field) : ℝ :=
  ∫ x in unitCube, ∑ j : Fin 3, (v x j) ^ 2

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixOrthogonal.lean
   Git blob: cd18244b4f2fd27fb4b74d3dd062dce688218fbd -/

def physicalFieldInner (a b : Field) : ℝ :=
  ∫ x in unitCube, inner ℝ (a x) (b x)

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalWeakMomentum.lean
   Git blob: 3350c5e99bc291e331d42ba01d622299dae550ba -/

structure CriticalPositiveSolenoidalTest (φ : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => φ z.1 z.2) {z | 0 < z.1}
  periodic : ∀ t : ℝ, 0 < t → SpatialPeriodic (φ t)
  solenoidal : ∀ t : ℝ, 0 < t → ∀ x : Vec, divergence (φ t) x = 0

def criticalWeakTransport (v φ : Field) : ℝ :=
  ∫ x in unitCube, inner ℝ (v x) ((fderiv ℝ φ x) (v x))

def criticalWeakMomentumIntegrand (ν : ℝ) (v φ : Velocity) (t : ℝ) : ℝ :=
  physicalFieldInner (v t) (timeDerivative φ t) +
    ν * physicalFieldInner (v t) (laplacian (φ t)) +
      criticalWeakTransport (v t) (φ t)

structure CriticalIntegratedWeakMomentum (ν : ℝ) (v : Velocity) : Prop where
  spatial_periodic : ∀ t : ℝ, 0 < t → SpatialPeriodic (v t)
  spatial_L2 : ∀ t : ℝ, 0 < t → MemLp (v t) 2 (volume.restrict unitCube)
  gradient_annihilation : ∀ (t : ℝ), 0 < t → ∀ p : Vec → ℝ,
    ContDiff ℝ ∞ p → SpatialPeriodic p → physicalFieldInner (v t) (gradient p) = 0
  test_integrable : ∀ φ : Velocity, CriticalPositiveSolenoidalTest φ →
    ∀ s t : ℝ, 0 < s → s ≤ t →
      IntervalIntegrable (fun r => physicalFieldInner (v r) (timeDerivative φ r)) volume s t ∧
      IntervalIntegrable (fun r => physicalFieldInner (v r) (laplacian (φ r))) volume s t ∧
      IntervalIntegrable (fun r => criticalWeakTransport (v r) (φ r)) volume s t
  momentum : ∀ φ : Velocity, CriticalPositiveSolenoidalTest φ →
    ∀ s t : ℝ, 0 < s → s ≤ t →
      physicalFieldInner (v t) (φ t) - physicalFieldInner (v s) (φ s) =
        ∫ r in s..t, criticalWeakMomentumIntegrand ν v φ r

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalH1.lean
   Git blob: c93ba99c044fcb16667077932a35a327d6f2a6a6 -/

structure CriticalPhysicalH1 (v : Field) (G : Vec → (Vec →L[ℝ] Vec)) : Prop where
  velocity_L2 : MemLp v 2 (volume.restrict unitCube)
  derivative_L2 : MemLp G 2 (volume.restrict unitCube)
  approximation : ∃ w : ℕ → Field,
    (∀ n, ContDiff ℝ ∞ (w n)) ∧ (∀ n, SpatialPeriodic (w n)) ∧
    Tendsto (fun n => eLpNorm (w n - v) 2 (volume.restrict unitCube)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fderiv ℝ (w n) - G) 2 (volume.restrict unitCube)) atTop (𝓝 0)

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalH1Algebra.lean
   Git blob: 61f5144deaa634da88c7c7d6dde6213fc2e5eecf -/

def criticalGradientEnergy (G : Vec → (Vec →L[ℝ] Vec)) : ℝ :=
  ∑ j : Fin 3, physicalEnergy (fun x => G x (unitVector j))

/- Source: regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLerayHopf.lean
   Git blob: d64e5ae5824c771bed9f6dcad8750a0fa53408c6 -/

abbrev CriticalPhysicalL2 := Lp Vec 2 (volume.restrict unitCube)

def criticalL2Representative {E : Type*} [NormedAddCommGroup E] (f : Vec → E) :
    Lp E 2 (volume.restrict unitCube) := by
  classical
  exact if hf : MemLp f 2 (volume.restrict unitCube) then hf.toLp f else 0

structure CriticalLerayHopf
    (ν : ℝ) (a₀ : CriticalPhysicalL2) (v : Velocity)
    (G : ℝ → Vec → (Vec →L[ℝ] Vec)) : Prop where
  momentum : CriticalIntegratedWeakMomentum ν v
  velocity_L2 : ∀ t : ℝ, 0 ≤ t → MemLp (v t) 2 (volume.restrict unitCube)
  velocity_energy_class : ∀ T : ℝ, 0 < T →
    MemLp (fun t => criticalL2Representative (v t)) ∞ (volume.restrict (Ioc (0 : ℝ) T))
  gradient_energy_class : ∀ T : ℝ, 0 < T →
    MemLp (fun t => criticalL2Representative (G t)) 2 (volume.restrict (Ioc (0 : ℝ) T))
  initial : v 0 =ᵐ[volume.restrict unitCube] (a₀ : Vec → Vec)
  weak_continuity : ∀ φ : Field, MemLp φ 2 (volume.restrict unitCube) →
    ContinuousOn (fun t => physicalFieldInner (v t) φ) (Ici 0)
  strong_trace : Tendsto
    (fun t => eLpNorm (v t - (a₀ : Vec → Vec)) 2 (volume.restrict unitCube))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  spatial_H1 : ∀ T : ℝ, 0 < T →
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T), CriticalPhysicalH1 (v t) (G t)
  dissipation_integrable : ∀ T : ℝ, 0 < T →
    IntervalIntegrable (fun t => criticalGradientEnergy (G t)) volume 0 T
  energy_initial : ∀ t : ℝ, 0 ≤ t →
    physicalEnergy (v t) + 2 * ν * (∫ r in (0 : ℝ)..t, criticalGradientEnergy (G r)) ≤ ‖a₀‖ ^ 2
  energy_intervals : ∀ T : ℝ, 0 < T →
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), ∀ t ∈ Icc s T,
      physicalEnergy (v t) + 2 * ν * (∫ r in s..t, criticalGradientEnergy (G r)) ≤
        physicalEnergy (v s)

end
end SingularClosure

namespace QuasiFeffermanB
open SingularClosure
noncomputable section

/- Source: Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean
   Git blob: 166b85ab4a1f85273348ae599abfb219eae4381d -/

structure EnergySigmaZero (a : CriticalPhysicalL2) : Prop where
  gradient_annihilation : ∀ p : Vec → ℝ,
    ContDiff ℝ ∞ p → SpatialPeriodic p →
      physicalFieldInner (a : Field) (SingularClosure.gradient p) = 0
  mean_zero : ∀ i : Fin 3,
    physicalFieldInner (a : Field) (fun _ => unitVector i) = 0

abbrev EnergyDatum := {a : CriticalPhysicalL2 // EnergySigmaZero a}

abbrev WeakGradientTrajectory := ℝ → Vec → (Vec →L[ℝ] Vec)

def LerayHopf (ν : ℝ) (a : CriticalPhysicalL2) (u : Velocity) : Prop :=
  ∃ G : WeakGradientTrajectory, CriticalLerayHopf ν a u G

def Shift (s : ℝ) (u : Velocity) : Velocity := fun t => u (s + t)

def SameVelocity (u v : Velocity) : Prop :=
  ∀ t : ℝ, 0 ≤ t → u t =ᵐ[volume.restrict unitCube] v t

def cutoff (a : CriticalPhysicalL2) (ν : ℝ) : ℝ :=
  ‖a‖ ^ 4 / (8 * Real.pi ^ 2 * ν ^ 5)

def safeCutoff (a : CriticalPhysicalL2) (ν : ℝ) : ℝ := 2 * cutoff a ν

/- Source: Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean
   Git blob: a5d49634bcb8466faaea307d62ff9a73056028ff -/

def tailSpacetime (δ : ℝ) : Set (ℝ × Vec) := {z | δ ≤ z.1}

structure ClassicalTail (ν δ : ℝ) (v : Velocity) (p : Pressure) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => v z.1 z.2) (tailSpacetime δ)
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => p z.1 z.2) (tailSpacetime δ)
  velocity_periodic : ∀ t : ℝ, δ ≤ t → SpatialPeriodic (v t)
  pressure_periodic : ∀ t : ℝ, δ ≤ t → SpatialPeriodic (p t)
  divergence_free : ∀ t : ℝ, δ ≤ t → ∀ x : Vec, divergence (v t) x = 0
  equation : ∀ t : ℝ, δ ≤ t → ∀ x : Vec,
    timeDerivative v t x + convection (v t) x + SingularClosure.gradient (p t) x =
      ν • laplacian (v t) x
  velocity_mean_zero : ∀ t : ℝ, δ ≤ t → MeanZero (v t)
  pressure_mean_zero : ∀ t : ℝ, δ ≤ t → PressureMeanZero (p t)

def HasSmoothTail (ν : ℝ) (u : Velocity) (δ : ℝ) : Prop :=
  ∃ (v : Velocity) (p : Pressure), ClassicalTail ν δ v p ∧
    ∀ t : ℝ, δ ≤ t → u t =ᵐ[volume.restrict unitCube] v t

def TailEnergyEquality (ν : ℝ) (u : Velocity)
    (G : WeakGradientTrajectory) (δ : ℝ) : Prop :=
  ∀ t : ℝ, δ ≤ t →
    physicalEnergy (u t) +
      2 * ν * (∫ r in δ..t, criticalGradientEnergy (G r)) = physicalEnergy (u δ)

def UniqueFuture (ν : ℝ) (u : Velocity)
    (G : WeakGradientTrajectory) (δ : ℝ) : Prop :=
  CriticalLerayHopf ν (criticalL2Representative (u δ)) (Shift δ u)
      (fun t => G (δ + t)) ∧
    ∀ (v : Velocity) (H : WeakGradientTrajectory),
      CriticalLerayHopf ν (criticalL2Representative (u δ)) v H →
        SameVelocity v (Shift δ u)

def QuasiFeffermanBStatement : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (a : CriticalPhysicalL2), EnergySigmaZero a →
    (∃ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν a u G) ∧
    ∀ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν a u G →
      HasSmoothTail ν u (safeCutoff a ν) ∧
      ∀ (δ : ℝ), cutoff a ν < δ →
        HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ

/-! New conditional acquisition interfaces. Each is an explicit obligation. -/
def QFBLHExistence : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (a : CriticalPhysicalL2), EnergySigmaZero a →
    ∃ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν a u G

def QFBStrictTail : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (a : CriticalPhysicalL2), EnergySigmaZero a →
    ∀ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν a u G →
      ∀ (δ : ℝ), cutoff a ν < δ →
        HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ

def QFBSafeCutoffBridge : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ (a : CriticalPhysicalL2)
    (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν a u G →
    (∀ δ : ℝ, cutoff a ν < δ → HasSmoothTail ν u δ) →
      HasSmoothTail ν u (safeCutoff a ν)

/-- Conditional root assembly; the three hypotheses remain to be supplied. -/
theorem QFB_FROM_LOCKED_ENDPOINTS
    (hExistence : QFBLHExistence)
    (hStrictTail : QFBStrictTail)
    (hSafeCutoff : QFBSafeCutoffBridge) :
    QuasiFeffermanBStatement := by
  intro ν hν a ha
  refine ⟨hExistence ν hν a ha, ?_⟩
  intro u G hu
  have ht : ∀ δ : ℝ, cutoff a ν < δ →
      HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ :=
    hStrictTail ν hν a ha u G hu
  exact ⟨hSafeCutoff ν hν a u G hu (fun δ hδ => (ht δ hδ).1), ht⟩

end
end QuasiFeffermanB
