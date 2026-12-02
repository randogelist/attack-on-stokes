import Spine.Bridges.Prelude
import GGH
import Spine.M02.CriticalFixedPoint

/-! # B02 · Linearized response

Implementation brief: Spine/bridges/B02.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B02

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The derivative, inverse laws, strict correction and Gram identity at one reference. -/
def conclusion {A Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (ν β : ℝ) (v : X) (y : Y) (trace : X → A) (dt stokes : X → Z)
    (B : X → X → Z) (join : A → Z → Y) (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    [Zero A] : Prop :=
  let N := nativeGraph ν trace dt stokes B join
  let e := y - N v
  let C := fun h k : X => -R (join 0 (B h k))
  HasFDerivAt N L v ∧
    (∀ h, L h = join (trace h) (dt h + ν • stokes h + B v h + B h v)) ∧
    (∀ h, R (L h) = h) ∧ (∀ b, L (R b) = b) ∧
    (∀ h k, ‖C h k‖ ≤ β * ‖h‖ * ‖k‖) ∧
    (4 * β * ‖R e‖ < 1 → ∃ w, w = R e + C w w ∧ N (v + w) = y) ∧
    ⟪e, R.adjoint (R e)⟫_ℝ = ‖R e‖ ^ 2

end

end AttackOnStokes.Bridges.B02
