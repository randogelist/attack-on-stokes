import QuasiFeffermanB.Endpoints.Root
import PriorityBasePO07.DimensionalTail

/-! Priority-Base, PO07. The input and trajectory are those of the native
unit three-torus contract. Global regularity from initial time additionally
requires a regular prefix matched to this trajectory. -/

set_option autoImplicit false

namespace PriorityBase

open QuasiFeffermanB SingularClosure

/-- The native root includes existence and a tail for every Leray–Hopf pair. -/
theorem PO07 : QuasiFeffermanBStatement :=
  QUASI_FEFFERMAN_B_COMPOSED

/-- Specializing the universal half preserves the same weak path and gradient
in the closed safe tail and in every strict restart conclusion. -/
theorem PO07_every_path
    (ν : ℝ) (hν : 0 < ν) (a : CriticalPhysicalL2) (ha : EnergySigmaZero a)
    (u : Velocity) (G : WeakGradientTrajectory) (hu : CriticalLerayHopf ν a u G) :
    HasSmoothTail ν u (safeCutoff a ν) ∧
      ∀ δ : ℝ, cutoff a ν < δ →
        HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ :=
  (PO07 ν hν a ha).2 u G hu

end PriorityBase
