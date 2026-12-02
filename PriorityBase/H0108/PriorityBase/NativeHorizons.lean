import PriorityBase.HorizonAssembly
import Spine.Bridges.HorizonRestart
namespace AttackOnStokes.Bridges.M4_4
open Set Filter MeasureTheory SingularClosure MethbokeAddon.WeakFouriermanB M3_2
open scoped Topology ContDiff InnerProductSpace
noncomputable section

/-- Smooth periodic momentum tests need not be divergence-free, so the
normalized pressure remains visible across the join. -/
structure MomentumTest where
  field : Velocity
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Vec => field z.1 z.2)
  periodic : ∀ t, SpatialPeriodic (field t)

abbrev PhysicalState := Field × (Vec → ℝ)

def momentumTrace (φ : MomentumTest) (t : ℝ) (u : PhysicalState) : ℝ :=
  ∫ x in unitCube, ⟪u.1 x,φ.field t x⟫_ℝ

def momentumRate (ν : ℝ) (φ : MomentumTest) (t : ℝ) (u : PhysicalState) : ℝ :=
  ∫ x in unitCube, ⟪u.1 x,deriv (fun s => φ.field s x) t + ν • laplacian (φ.field t) x +
    fderiv ℝ (φ.field t) x (u.1 x)⟫_ℝ + u.2 x * divergence (φ.field t) x

def spatialConstraints (_ : ℝ) (v : PhysicalState) : Prop :=
  SpatialPeriodic v.1 ∧ SpatialPeriodic v.2 ∧ MeanZero v.1 ∧ PressureMeanZero v.2 ∧
    ∀ x, divergence v.1 x = 0

def nativePeriodicContext (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ν : ℝ) (energy : ℝ → PhysicalState → ℝ) : Context Field PhysicalPair :=
  horizonContext Z (physicalFront ν) (M3_2.periodicContext ν).matchedPeriodicTail
    (M3_2.periodicContext ν).glued momentumTrace (momentumRate ν) energy spatialConstraints

/-- Exact uniqueness and restriction on half-open physical time, including
the original pressure gauge, a safe-order restart at a terminal trace, and
the separately matched QFB splice from the very same Leray–Hopf path. -/
theorem periodicHorizonConclusion (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ν : ℝ) (hν : 0 < ν) (energy : ℝ → PhysicalState → ℝ) :
    conclusion (nativePeriodicContext Z ν energy) := by
  apply nativeHorizons
  · intro a s t u _ hst hu
    exact initial_front_restrict ν t s a _ _ hu hst
  · intro a s u v hs hu hv
    exact initial_front_congr ν s a _ _ _ _ hu hs (fun t ht => congrArg Prod.fst (hv ht).symm)
      (fun t ht => congrArg Prod.snd (hv ht).symm)
  · intro a s u v hs hu hv t ht
    have H := initial_classical_front_unique ν s s a (velocityOf u) (velocityOf v) (pressureOf u) (pressureOf v)
      hν hs hs hu hv t (by simpa using ht)
    exact Prod.ext H.1 H.2
  · intro a x y hm s _
    have H := (M3_2.periodicConclusion ν hν).2.2 a x y hm
    exact global_smooth_to_initial_front ν s a _ _ H

#print axioms periodicHorizonConclusion
end
end AttackOnStokes.Bridges.M4_4
