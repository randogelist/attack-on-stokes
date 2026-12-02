import Spine.Bridges.Prelude
import Mathlib.Analysis.InnerProductSpace.PiL2
import Spine.M03.FinitePacket

/-! # B03 · Prime-band tangent libraries

Implementation brief: Spine/bridges/B03.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B03

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- A family of calibrated finite Hilbert libraries for this operator. -/
def conclusion (L : X →L[ℝ] Y) (primeBandTrials : ℕ → Set X) : Prop :=
  ∃ (k : ℕ → ℕ) (i : ∀ m, EuclideanSpace ℝ (Fin (k m)) →ₗᵢ[ℝ] X),
    let P := fun m => (i m).toContinuousLinearMap.comp (i m).toContinuousLinearMap.adjoint
    let Ξ := fun m => L.comp (i m).toContinuousLinearMap
    let G := fun m => (L.comp (P m)).comp L.adjoint
    (∀ m, Set.range (i m) ⊆ primeBandTrials m) ∧
    (∀ m, Set.range (i m) ⊆ Set.range (i (m + 1))) ∧
    Dense (⋃ m, Set.range (i m)) ∧
    (∀ m x, P m (P m x) = P m x ∧ (P m).adjoint x = P m x) ∧
    (∀ m, Set.range (P m) = Set.range (i m) ∧ G m = (Ξ m).comp (Ξ m).adjoint) ∧
    (∀ m r, 0 ≤ ⟪r, G m r⟫_ℝ ∧ ⟪r, G m r⟫_ℝ ≤ ⟪r, L (L.adjoint r)⟫_ℝ) ∧
    (∀ x, Filter.Tendsto (fun m => P m x) Filter.atTop (nhds x)) ∧
    (∀ r, Filter.Tendsto (fun m => G m r) Filter.atTop (nhds (L (L.adjoint r))))

end

end AttackOnStokes.Bridges.B03
